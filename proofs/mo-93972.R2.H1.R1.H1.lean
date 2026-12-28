import OMAReductions.R_mo_93972_R2_H1_R1
import Mathlib

-- Credit: @yi908478-oss
-- Source: https://mathoverflow.net/questions/93972
/-!
## A weak partial coloring with an arbitrary prescribed red row

We prove H1 of @ihor-sokoliuk's partial-coloring reduction. The positions
are edges of a simple 9-regular graph, the rows are vertices, and each block
is an eight-edge matching. Fix the nine edges at a specified vertex red.
Each block then has r red and 3 blue places left, with r equal to 2 or 3.

Minimize the sum over blocks of |a-r| + |c-3|, where a and c count the
remaining edges preferred red or blue at both ends. Also charge each
blue preference once per incident fixed edge. A preference flip has nine
unit contributions, so at most four can decrease the potential. Protect
all other positions and one additional position for each critical row.
We reserve the latter by Hall with different capacities for mixed edges.
The last two undecided positions of each block give the two orientations
in the statement. This step does not choose simultaneous orientations.

ChatGPT supplied the potential and reservation argument. The proof below
uses integer bounds for the Hall test and checks the vote counts directly.
-/

namespace ReserveBlock

open Finset
open scoped Classical

/-- Reserve three places outside both sets, three inside both sets,
and one place on each side of their symmetric difference. -/
theorem color (F X Y : Finset (Fin 8)) (hf : 7 ≤ F.card)
    (hx : X ⊆ F) (hy : Y ⊆ F) (cx : X.card + 3 ≤ F.card)
    (cy : Y.card ≤ 5) (ci : (X ∩ Y).card ≤ 2) :
    ∃ a : Bool → Finset (Fin 8), (∀ t, (a t).card = 4) ∧
      (a true ∩ a false).card = 3 ∧
      (∀ j, j ∉ F → j ∈ a true ∧ j ∈ a false) ∧
      (∀ j ∈ X, j ∈ a true ∨ j ∈ a false) ∧
      (∀ j ∈ Y, j ∉ a true ∨ j ∉ a false) := by
  -- Choose the three places in neither set, using as much of Y as possible.
  have hfx : 3 ≤ (F \ X).card := by
    rw [card_sdiff_of_subset hx]
    omega
  have hyx : Y \ X ⊆ F \ X := fun _ h => mem_sdiff.mpr ⟨hy (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have pick : ∃ B : Finset (Fin 8), B ⊆ F \ X ∧ B.card = 3 ∧ (Y ∪ B).card ≤ 5 := by
    by_cases h : 3 ≤ (Y \ X).card
    · obtain ⟨B, hb, cb⟩ := exists_subset_card_eq h
      have hby : B ⊆ Y := hb.trans sdiff_subset
      refine ⟨B, hb.trans hyx, cb, ?_⟩
      rw [union_eq_left.mpr hby]
      exact cy
    · obtain ⟨B, hsmall, hb, cb⟩ :=
        exists_subsuperset_card_eq hyx (show (Y \ X).card ≤ 3 by omega) hfx
      refine ⟨B, hb, cb, ?_⟩
      have hdiff : Y \ B ⊆ X ∩ Y := by
        intro j hj
        obtain ⟨hjy, hjb⟩ := mem_sdiff.mp hj
        refine mem_inter.mpr ⟨?_, hjy⟩
        by_contra hjx
        exact hjb (hsmall (mem_sdiff.mpr ⟨hjy, hjx⟩))
      have small := (card_le_card hdiff).trans ci
      rw [← card_sdiff_add_card Y B, cb]
      omega
  obtain ⟨B, hb, cb, cub⟩ := pick
  -- T has five elements. Its complement belongs to both sets.
  have hub : Y ∪ B ⊆ F := union_subset hy (hb.trans sdiff_subset)
  obtain ⟨T, hut, htf, ct⟩ := exists_subsuperset_card_eq hub cub (by omega)
  have hbt : B ⊆ T := fun _ hj => hut (mem_union.mpr (Or.inr hj))
  have hyt : Y ⊆ T := fun _ hj => hut (mem_union.mpr (Or.inl hj))
  have cpair : (T \ B).card = 2 := by rw [card_sdiff_of_subset hbt, ct, cb]
  obtain ⟨x, y, hxy, pair⟩ := card_eq_two.mp cpair
  let R : Finset (Fin 8) := univ \ T
  have cr : R.card = 3 := by
    dsimp [R]
    rw [card_sdiff_of_subset (subset_univ T), ct]
    simp
  have hin : ∀ j, j ∉ T → j ∈ R := fun j hj => mem_sdiff.mpr ⟨mem_univ j, hj⟩
  have hout : ∀ j ∈ T, j ∉ R := fun _ hj => notMem_sdiff_of_mem_right hj
  have hxt : x ∈ T := (mem_sdiff.mp (show x ∈ T \ B by rw [pair]; simp)).1
  have hyt' : y ∈ T := (mem_sdiff.mp (show y ∈ T \ B by rw [pair]; simp)).1
  let a : Bool → Finset (Fin 8) := fun b => if b then insert x R else insert y R
  have common : a true ∩ a false = R := by
    change insert x R ∩ insert y R = R
    ext j
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases h₁ with rfl | hj
      · exact h₂.resolve_left hxy
      · exact hj
    · intro hj
      exact ⟨Or.inr hj, Or.inr hj⟩
  refine ⟨a, ?_, by rw [common, cr], ?_, ?_, ?_⟩
  · intro b
    cases b
    · change (insert y R).card = 4
      rw [card_insert_of_notMem (hout y hyt'), cr]
    · change (insert x R).card = 4
      rw [card_insert_of_notMem (hout x hxt), cr]
  · intro j hj
    change j ∈ insert x R ∧ j ∈ insert y R
    have hjr := hin j (fun jt => hj (htf jt))
    exact ⟨mem_insert_of_mem hjr, mem_insert_of_mem hjr⟩
  · intro j hj
    change j ∈ insert x R ∨ j ∈ insert y R
    by_cases ht : j ∈ T
    · have hnb : j ∉ B := fun jb => (mem_sdiff.mp (hb jb)).2 hj
      have hs : j ∈ T \ B := mem_sdiff.mpr ⟨ht, hnb⟩
      rw [pair] at hs
      rcases mem_insert.mp hs with h | h
      · exact Or.inl (mem_insert.mpr (Or.inl h))
      · exact Or.inr (mem_insert.mpr (Or.inl (mem_singleton.mp h)))
    · exact Or.inl (mem_insert_of_mem (hin j ht))
  · intro j hj
    by_cases ha : j ∈ a true
    · right
      intro hb'
      have hr := mem_inter.mpr ⟨ha, hb'⟩
      rw [common] at hr
      exact hout j (hyt hj) hr
    · exact Or.inl ha

end ReserveBlock

/-!
# A simultaneous capacity bound for representatives

A block b provides cap b labelled slots. A row using b through its
restricted set E can use only the first mix b slots. We apply Hall to
these labelled choices and then forget their labels.
-/

namespace ReserveSlots
open Finset
open scoped Classical

variable {I B : Type}

private def slots [DecidableEq B] (D E : I → Finset B) (cap mix : B → ℕ) (i : I) :
    Finset (Σ _ : B, ℕ) :=
  (D i).sigma fun b => range (if b ∈ E i then mix b else cap b)

private theorem mem_slots [DecidableEq B] {D E : I → Finset B} {cap mix : B → ℕ}
    {i : I} {z : Σ _ : B, ℕ} :
    z ∈ slots D E cap mix i ↔
      z.1 ∈ D i ∧ z.2 < (if z.1 ∈ E i then mix z.1 else cap z.1) := by
  rw [slots, mem_sigma, mem_range]

/-- A column contributes every slot if any unrestricted row uses it.
Otherwise its contribution is determined by the restricted rows. -/
private noncomputable def width [DecidableEq B] [DecidableEq I]
    (L : Finset I) (D E : I → Finset B) (cap mix : B → ℕ) (b : B) : ℕ :=
  if ∃ i ∈ L, b ∈ D i ∧ b ∉ E i then cap b
  else if ∃ i ∈ L, b ∈ E i then mix b
  else 0

private theorem count_columns [Fintype B] [DecidableEq B] (L : Finset I) (D : I → Finset B) :
    (∑ b : B, (L.filter (fun i => b ∈ D i)).card) = ∑ i ∈ L, (D i).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have he : (univ.filter (fun b => b ∈ D i)) = D i := by ext b; simp
  exact (card_filter (fun b => b ∈ D i) univ).symm.trans (congrArg card he)

/-- The only exception to the usual incidence bound is a column of
width five in the second mode, where at most sixteen rows occur. -/
private theorem column [DecidableEq B] [DecidableEq I]
    (t : Bool) (S : Finset I) (D E : I → Finset B) (cap mix : B → ℕ)
    (hD : ∀ b, if t then (S.filter (fun i => b ∈ D i)).card ≤ 4 * cap b
      else cap b = 5 ∧ (S.filter (fun i => b ∈ D i)).card ≤ 16)
    (hE : ∀ b, (S.filter (fun i => b ∈ E i)).card ≤ (if t then 4 else 3) * mix b)
    (L : Finset I) (hL : L ⊆ S) (b : B) :
    (L.filter (fun i => b ∈ D i)).card ≤ (if t then 4 else 3) * width L D E cap mix b ∨
      (t = false ∧ width L D E cap mix b = 5 ∧
        (L.filter (fun i => b ∈ D i)).card ≤ 16) := by
  by_cases free : ∃ i ∈ L, b ∈ D i ∧ b ∉ E i
  · have wide : width L D E cap mix b = cap b := by rw [width, if_pos free]
    have le := card_le_card (filter_subset_filter (fun i => b ∈ D i) hL)
    by_cases ht : t = true
    · left
      have lim : (S.filter (fun i => b ∈ D i)).card ≤ 4 * cap b := by
        simpa [ht] using hD b
      rw [wide, if_pos ht]
      exact le.trans lim
    · right
      have hf : t = false := by simpa using ht
      have lim : cap b = 5 ∧ (S.filter (fun i => b ∈ D i)).card ≤ 16 := by
        simpa [hf] using hD b
      exact ⟨hf, wide.trans lim.1, le.trans lim.2⟩
  · left
    have restricted (i : I) (hi : i ∈ L) (hb : b ∈ D i) : b ∈ E i := by
      by_contra hn
      exact free ⟨i, hi, hb, hn⟩
    by_cases used : ∃ i ∈ L, b ∈ E i
    · have inc : L.filter (fun i => b ∈ D i) ⊆ S.filter (fun i => b ∈ E i) := by
        intro i hi
        obtain ⟨hi, hb⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hL hi, restricted i hi hb⟩
      rw [width, if_neg free, if_pos used]
      exact (card_le_card inc).trans (hE b)
    · have empty : L.filter (fun i => b ∈ D i) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi, hb⟩ := mem_filter.mp hi
        exact used ⟨i, hi, restricted i hi hb⟩
      rw [empty, card_empty]
      exact Nat.zero_le _

private theorem enough_slots [Fintype B] [DecidableEq B] [DecidableEq I]
    (t : Bool) (S : Finset I) (D E : I → Finset B) (cap mix : B → ℕ)
    (hmin : ∀ i ∈ S, (if t then 4 else 3) ≤ (D i).card)
    (hdef : ∀ L ⊆ S, 4 * L.card ≤ (∑ i ∈ L, (D i).card) + 9)
    (hD : ∀ b, if t then (S.filter (fun i => b ∈ D i)).card ≤ 4 * cap b
      else cap b = 5 ∧ (S.filter (fun i => b ∈ D i)).card ≤ 16)
    (hE : ∀ b, (S.filter (fun i => b ∈ E i)).card ≤ (if t then 4 else 3) * mix b)
    (L : Finset I) (hL : L ⊆ S) :
    L.card ≤ ∑ b : B, width L D E cap mix b := by
  have bound := column t S D E cap mix hD hE L hL
  by_cases large : t = false ∧ 16 ≤ L.card
  · have total : (∑ b : B, 5 * (L.filter (fun i => b ∈ D i)).card) ≤
        ∑ b : B, 16 * width L D E cap mix b := by
      apply sum_le_sum
      intro b _
      rcases bound b with h | ⟨_, hw, hc⟩
      · rw [if_neg (by simp [large.1] : ¬ t = true)] at h
        omega
      · omega
    rw [← mul_sum, ← mul_sum, count_columns] at total
    have deficit := hdef L hL
    have size := large.2
    omega
  · have total : (∑ b : B, (L.filter (fun i => b ∈ D i)).card) ≤
        ∑ b : B, (if t then 4 else 3) * width L D E cap mix b := by
      apply sum_le_sum
      intro b _
      rcases bound b with h | ⟨hf, hw, _⟩
      · exact h
      · have small : ¬ 16 ≤ L.card := fun h => large ⟨hf, h⟩
        have le := card_filter_le L (fun i => b ∈ D i)
        rw [hw, if_neg (by simp [hf] : ¬ t = true)]
        omega
    rw [count_columns, ← mul_sum] at total
    have lower : (if t then 4 else 3) * L.card ≤ ∑ i ∈ L, (D i).card := by
      calc
        _ = ∑ _i ∈ L, (if t then 4 else 3 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun i hi => hmin i (hL hi)
    exact Nat.le_of_mul_le_mul_left (lower.trans total) (by cases t <;> decide)

/-- The complete ranges counted by width fit inside the union in Hall's condition. -/
private theorem match_slots [Fintype B] [DecidableEq B] [DecidableEq I]
    (S : Finset I) (D E : I → Finset B) (cap mix : B → ℕ)
    (hsub : ∀ i ∈ S, E i ⊆ D i)
    (hsize : ∀ L ⊆ S, L.card ≤ ∑ b : B, width L D E cap mix b) :
    ∃ f : ↥S → (Σ _ : B, ℕ), Function.Injective f ∧
      ∀ i, f i ∈ slots D E cap mix i.val := by
  let options : ↥S → Finset (Σ _ : B, ℕ) := fun i => slots D E cap mix i.val
  have hall : ∀ A : Finset ↥S, A.card ≤ (A.biUnion options).card := by
    intro A
    let L : Finset I := A.image Subtype.val
    have hL : L ⊆ S := by
      intro i hi
      obtain ⟨u, _, rfl⟩ := mem_image.mp hi
      exact u.property
    let pool : Finset (Σ _ : B, ℕ) :=
      univ.sigma fun b => range (width L D E cap mix b)
    have inc : pool ⊆ A.biUnion options := by
      intro z hz
      have rank : z.2 < width L D E cap mix z.1 := mem_range.mp (mem_sigma.mp hz).2
      rw [width] at rank
      by_cases free : ∃ i ∈ L, z.1 ∈ D i ∧ z.1 ∉ E i
      · rw [if_pos free] at rank
        obtain ⟨i, hi, bd, be⟩ := free
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
        refine mem_biUnion.mpr ⟨u, hu, ?_⟩
        change z ∈ slots D E cap mix u.val
        rw [mem_slots, if_neg be]
        exact ⟨bd, rank⟩
      · rw [if_neg free] at rank
        by_cases used : ∃ i ∈ L, z.1 ∈ E i
        · rw [if_pos used] at rank
          obtain ⟨i, hi, be⟩ := used
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
          refine mem_biUnion.mpr ⟨u, hu, ?_⟩
          change z ∈ slots D E cap mix u.val
          rw [mem_slots, if_pos be]
          exact ⟨hsub u.val u.property be, rank⟩
        · rw [if_neg used] at rank
          exact (Nat.not_lt_zero _ rank).elim
    calc
      A.card = L.card := (card_image_of_injective A Subtype.val_injective).symm
      _ ≤ ∑ b : B, width L D E cap mix b := hsize L hL
      _ = pool.card := by simp [pool]
      _ ≤ _ := card_le_card inc
  exact (all_card_le_biUnion_card_iff_existsInjective' options).mp hall

/-- Select a single block per row with both the total and the restricted
capacity constraints. The two modes have different incidence bounds. -/
theorem allocate {I B : Type} [Fintype B] [DecidableEq B] [DecidableEq I]
    (t : Bool) (S : Finset I) (D E : I → Finset B) (cap mix : B → ℕ)
    (hsub : ∀ i ∈ S, E i ⊆ D i)
    (hmu : ∀ b, mix b ≤ cap b)
    (hmin : ∀ i ∈ S, (if t then 4 else 3) ≤ (D i).card)
    (hdef : ∀ L ⊆ S, 4 * L.card ≤ (∑ i ∈ L, (D i).card) + 9)
    (hD : ∀ b, if t then (S.filter (fun i => b ∈ D i)).card ≤ 4 * cap b
      else cap b = 5 ∧ (S.filter (fun i => b ∈ D i)).card ≤ 16)
    (hE : ∀ b, (S.filter (fun i => b ∈ E i)).card ≤ (if t then 4 else 3) * mix b) :
    ∃ Z : I → Finset B,
      (∀ i ∈ S, Z i ⊆ D i ∧ (Z i).card = 1) ∧
      (∀ i, i ∉ S → Z i = ∅) ∧
      ∀ b, (S.filter (fun i => b ∈ Z i)).card ≤ cap b ∧
        (S.filter (fun i => b ∈ Z i ∧ b ∈ E i)).card ≤ mix b := by
  obtain ⟨f, inj, good⟩ := match_slots S D E cap mix hsub
    (enough_slots t S D E cap mix hmin hdef hD hE)
  let Z : I → Finset B := fun i =>
    if hi : i ∈ S then {(f ⟨i, hi⟩).1} else ∅
  let pos : I → ℕ := fun i =>
    if hi : i ∈ S then (f ⟨i, hi⟩).2 else 0
  have chosen {i : I} {b : B} (hi : i ∈ S) (hb : b ∈ Z i) :
      (f ⟨i, hi⟩).1 = b := by
    have e : b = (f ⟨i, hi⟩).1 := by simpa [Z, hi] using hb
    exact e.symm
  have bound (b : B) (A : Finset I) (k : ℕ)
      (ha : ∀ i ∈ A, i ∈ S ∧ b ∈ Z i ∧ (if b ∈ E i then mix b else cap b) ≤ k) :
      A.card ≤ k := by
    rw [← card_range k]
    apply card_le_card_of_injOn pos
    · intro i hi
      obtain ⟨hs, hb, hk⟩ := ha i hi
      have hr := (mem_slots.mp (good ⟨i, hs⟩)).2
      have lt : pos i < (if b ∈ E i then mix b else cap b) := by
        simpa only [pos, dif_pos hs, chosen hs hb] using hr
      exact mem_range.mpr (lt.trans_le hk)
    · intro i hi j hj eq
      obtain ⟨si, bi, _⟩ := ha i hi
      obtain ⟨sj, bj, _⟩ := ha j hj
      have one := (chosen si bi).trans (chosen sj bj).symm
      have two : (f ⟨i, si⟩).2 = (f ⟨j, sj⟩).2 := by
        simpa only [pos, dif_pos si, dif_pos sj] using eq
      have same : f ⟨i, si⟩ = f ⟨j, sj⟩ := Sigma.ext one (heq_of_eq two)
      exact congrArg (fun u : ↥S => u.val) (inj same)
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro i hi
    have hd : (f ⟨i, hi⟩).1 ∈ D i := (mem_slots.mp (good ⟨i, hi⟩)).1
    simpa [Z, hi] using hd
  · intro i hi
    simp [Z, hi]
  · intro b
    constructor
    · apply bound b
      intro i hi
      obtain ⟨hs, hb⟩ := mem_filter.mp hi
      refine ⟨hs, hb, ?_⟩
      split
      · exact hmu b
      · exact le_rfl
    · apply bound b
      intro i hi
      obtain ⟨hs, hb, he⟩ := mem_filter.mp hi
      exact ⟨hs, hb, by rw [if_pos he]⟩

end ReserveSlots

namespace ReserveLocal

open Finset

def keep (A M P : Finset (Fin 8)) (u v : ℕ) : Finset (Fin 8) :=
  (if A.card ≤ u then A else ∅) ∪ (if v = 0 then M else ∅) ∪ P

private theorem keep_cases {A M P : Finset (Fin 8)} {u v : ℕ} {x : Fin 8}
    (hx : x ∈ keep A M P u v) :
    x ∈ A ∨ (v = 0 ∧ x ∈ M) ∨ x ∈ P := by
  unfold keep at hx
  rcases mem_union.mp hx with h | h
  · rcases mem_union.mp h with hA | hM
    · by_cases h : A.card ≤ u
      · rw [if_pos h] at hA
        exact Or.inl hA
      · simp [h] at hA
    · by_cases h : v = 0
      · rw [if_pos h] at hM
        exact Or.inr (Or.inl ⟨h, hM⟩)
      · simp [h] at hM
  · exact Or.inr (Or.inr h)

private theorem keep_subset (A M P : Finset (Fin 8)) (u v : ℕ)
    (hp : P ⊆ A ∪ M) : keep A M P u v ⊆ A ∪ M := by
  intro x hx
  rcases keep_cases hx with hA | ⟨_, hM⟩ | hP
  · exact mem_union.mpr (Or.inl hA)
  · exact mem_union.mpr (Or.inr hM)
  · exact hp hP

private theorem keep_bound (A M P : Finset (Fin 8)) (u v L : ℕ)
    (hp : P ⊆ A ∪ M) (hn : P.card ≤ L)
    (hzero : v = 0 → A.card + M.card ≤ L)
    (hsmall : A.card ≤ u → A.card + (P ∩ M).card ≤ L) :
    (keep A M P u v).card ≤ L := by
  by_cases hv : v = 0
  · exact (card_le_card (keep_subset A M P u v hp)).trans
      ((card_union_le A M).trans (hzero hv))
  by_cases hu : A.card ≤ u
  · have hs : keep A M P u v ⊆ A ∪ (P ∩ M) := by
      intro x hx
      rcases keep_cases hx with hA | ⟨hz, _⟩ | hP
      · exact mem_union.mpr (Or.inl hA)
      · exact (hv hz).elim
      · rcases mem_union.mp (hp hP) with hA | hM
        · exact mem_union.mpr (Or.inl hA)
        · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hP, hM⟩))
    exact (card_le_card hs).trans ((card_union_le A (P ∩ M)).trans (hsmall hu))
  · simpa [keep, hu, hv] using hn

theorem count (A C M P Q : Finset (Fin 8)) (r : ℕ)
    (ha : Disjoint A C) (hb : Disjoint A M) (hc : Disjoint C M)
    (ht : A.card + C.card + M.card = r + 5)
    (hp : P ⊆ A ∪ M) (hq : Q ⊆ C ∪ M)
    (pn : P.card ≤ r + 2) (qn : Q.card ≤ 5)
    (pm : (P ∩ M).card ≤ 2)
    (qm : (Q ∩ M).card ≤ if 3 ≤ C.card then 2 else 3) :
    let X := keep A M P r (3 - C.card)
    let Y := keep C M Q 3 (r - A.card)
    X ⊆ A ∪ M ∧ Y ⊆ C ∪ M ∧ X.card ≤ r + 2 ∧ Y.card ≤ 5 ∧ (X ∩ Y).card ≤ 2 := by
  let X := keep A M P r (3 - C.card)
  let Y := keep C M Q 3 (r - A.card)
  have hX : X ⊆ A ∪ M := keep_subset A M P r (3 - C.card) hp
  have hY : Y ⊆ C ∪ M := keep_subset C M Q 3 (r - A.card) hq
  refine ⟨hX, hY, ?_, ?_, ?_⟩
  · exact keep_bound A M P r (3 - C.card) (r + 2) hp pn (by intro hz; omega) (by intro hs; omega)
  · apply keep_bound C M Q 3 (r - A.card) 5 hq qn
    · intro hz
      omega
    · intro hs
      split at qm <;> omega
  · have info : ∀ x ∈ X ∩ Y, x ∈ M ∧ (3 ≤ C.card ∨ x ∈ P) ∧ (r ≤ A.card ∨ x ∈ Q) := by
      intro x h
      obtain ⟨hx, hy⟩ := mem_inter.mp h
      have na : x ∉ A := by
        intro hA
        rcases mem_union.mp (hY hy) with hC | hM
        · exact disjoint_left.mp ha hA hC
        · exact disjoint_left.mp hb hA hM
      have hm : x ∈ M := (mem_union.mp (hX hx)).resolve_left na
      have nc : x ∉ C := fun hC => disjoint_left.mp hc hC hm
      refine ⟨hm, ?_, ?_⟩
      · rcases keep_cases (show x ∈ keep A M P r (3 - C.card) from hx) with hA | ⟨hz, _⟩ | hP
        · exact (na hA).elim
        · exact Or.inl (by omega)
        · exact Or.inr hP
      · rcases keep_cases (show x ∈ keep C M Q 3 (r - A.card) from hy) with hC | ⟨hz, _⟩ | hQ
        · exact (nc hC).elim
        · exact Or.inl (by omega)
        · exact Or.inr hQ
    by_cases hC : 3 ≤ C.card
    · by_cases hA : r ≤ A.card
      · have hs : X ∩ Y ⊆ M := by
          intro x hx
          exact (info x hx).1
        exact (card_le_card hs).trans (by omega)
      · have hs : X ∩ Y ⊆ Q ∩ M := by
          intro x hx
          exact mem_inter.mpr ⟨(info x hx).2.2.resolve_left hA, (info x hx).1⟩
        rw [if_pos hC] at qm
        exact (card_le_card hs).trans qm
    · have hs : X ∩ Y ⊆ P ∩ M := by
        intro x hx
        exact mem_inter.mpr ⟨(info x hx).2.1.resolve_left hC, (info x hx).1⟩
      exact (card_le_card hs).trans pm

end ReserveLocal

namespace RedAnchor
open Finset
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]

/-- Every position has two endpoints. In each block the positions form
a matching. The nine positions of a specified row o will be red. -/
structure Frame (B I : Type) [Fintype I] [DecidableEq B] where
  T : I → Finset (B × Fin 8)
  o : I
  nine : ∀ i, (T i).card = 9
  inj : ∀ i, Set.InjOn Prod.fst (↑(T i) : Set (B × Fin 8))
  two : ∀ p, (univ.filter (fun i => p ∈ T i)).card = 2
  simple : ∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1

namespace Frame
variable (G : Frame B I)

def ends (b : B) (j : Fin 8) : Finset I :=
  univ.filter (fun i => (b,j) ∈ G.T i)

@[simp] theorem end_iff (b : B) (j : Fin 8) (i : I) :
    i ∈ G.ends b j ↔ (b,j) ∈ G.T i := by simp [ends]

theorem two_ends (b : B) (j : Fin 8) : (G.ends b j).card = 2 := G.two _

theorem partner {i : I} {b : B} {j : Fin 8} (h : (b,j) ∈ G.T i) :
    ∃ k, k ≠ i ∧ G.ends b j = {i,k} := by
  have hi := (G.end_iff b j i).2 h
  obtain ⟨x,y,hn,hxy⟩ := card_eq_two.mp (G.two_ends b j)
  rw [hxy] at hi ⊢
  rcases mem_insert.mp hi with rfl|hm
  · exact ⟨y,hn.symm,rfl⟩
  · obtain rfl := mem_singleton.mp hm
    exact ⟨x,hn,Finset.pair_comm _ _⟩

theorem only {i k l : I} {p : B × Fin 8} (hi : p ∈ G.T i)
    (hk : p ∈ G.T k) (hl : p ∈ G.T l) (hki : k ≠ i) (hli : l ≠ i) : k = l := by
  rcases p with ⟨b,j⟩
  obtain ⟨v,_,e⟩ := G.partner hi
  have x := (G.end_iff b j k).2 hk
  have y := (G.end_iff b j l).2 hl
  rw [e] at x y
  simp only [mem_insert,mem_singleton,hki,hli,false_or] at x y
  exact x.trans y.symm

def fixed (i : I) := G.T i ∩ G.T G.o
def rest (i : I) := G.T i \ G.T G.o
def live (i : I) := (G.rest i).image Prod.fst
def free (b : B) := univ.filter fun j : Fin 8 => (b,j) ∉ G.T G.o

theorem card_live (i : I) : (G.live i).card + (G.fixed i).card = 9 := by
  have h : Set.InjOn Prod.fst (↑(G.rest i) : Set (B × Fin 8)) :=
    (G.inj i).mono (fun _ h => (mem_sdiff.mp h).1)
  rw [live,card_image_of_injOn h,rest,fixed,card_sdiff_add_card_inter,G.nine]

theorem fixed_sum (S : Finset I) (hs : ∀ i ∈ S, i ≠ G.o) :
    (∑ i ∈ S, (G.fixed i).card) ≤ 9 := by
  have hd : (↑S : Set I).PairwiseDisjoint G.fixed := by
    intro i hi k hk hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,b⟩ := mem_inter.mp hp
    exact hn (G.only b a (mem_inter.mp hq).1 (hs _ hi) (hs _ hk))
  rw [← card_biUnion hd,← G.nine G.o]
  apply card_le_card
  intro p hp
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
  exact (mem_inter.mp h).2

theorem unique {i : I} {b : B} {j k : Fin 8}
    (hj : (b,j) ∈ G.T i) (hk : (b,k) ∈ G.T i) : j = k :=
  (Prod.mk.inj (G.inj i hj hk rfl)).2

theorem free_bounds (b : B) : 7 ≤ (G.free b).card ∧ (G.free b).card ≤ 8 := by
  have lt : (univ.filter fun j : Fin 8 => (b,j) ∈ G.T G.o).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    exact G.unique (mem_filter.mp hj).2 (mem_filter.mp hk).2
  have e := card_filter_add_card_filter_not (s := univ) (fun j : Fin 8 => (b,j) ∈ G.T G.o)
  change _ + (G.free b).card = _ at e
  rw [card_univ,Fintype.card_fin] at e
  omega

def pos (i : I) (b : B) : Fin 8 :=
  if h : ∃ j, (b,j) ∈ G.T i then h.choose else 0

theorem pos_eq {i : I} {b : B} {j : Fin 8} (hj : (b,j) ∈ G.T i) :
    G.pos i b = j := by
  have h : ∃ j, (b,j) ∈ G.T i := ⟨j,hj⟩
  rw [pos,dif_pos h]
  exact G.unique h.choose_spec hj

theorem live_of {i : I} {b : B} {j : Fin 8} (hj : (b,j) ∈ G.T i)
    (hf : j ∈ G.free b) : b ∈ G.live i :=
  mem_image.mpr ⟨(b,j),mem_sdiff.mpr ⟨hj,(mem_filter.mp hf).2⟩,rfl⟩

theorem at_live {i : I} {b : B} (h : b ∈ G.live i) :
    (b,G.pos i b) ∈ G.T i ∧ G.pos i b ∈ G.free b := by
  obtain ⟨⟨b,j⟩,hp,rfl⟩ := mem_image.mp h
  obtain ⟨a,c⟩ := mem_sdiff.mp hp
  dsimp
  rw [G.pos_eq a]
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,c⟩⟩

def quota (b : B) (t : Bool) := if t then (G.free b).card - 5 else 3

def mono (s : I → Bool) (b : B) (t : Bool) :=
  (G.free b).filter fun j => ∀ i ∈ G.ends b j, s i = t

def mixed (s : I → Bool) (b : B) :=
  G.free b \ (G.mono s b true ∪ G.mono s b false)

theorem mono_sub (s : I → Bool) (b : B) (t : Bool) : G.mono s b t ⊆ G.free b :=
  filter_subset _ _

theorem conflict (s : I → Bool) (b : B) :
    Disjoint (G.mono s b true) (G.mono s b false) := by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (G.ends b j).card by rw [G.two_ends]; decide)
  have hi' := (mem_filter.mp hj).2 i hi
  have hi'' := (mem_filter.mp hk).2 i hi
  simp [hi'] at hi''

theorem totals (s : I → Bool) (b : B) :
    (G.mono s b true).card + (G.mono s b false).card + (G.mixed s b).card =
    G.quota b true + 5 := by
  have hs := union_subset (G.mono_sub s b true) (G.mono_sub s b false)
  have e := card_sdiff_of_subset hs
  rw [card_union_of_disjoint (G.conflict s b)] at e
  have h := card_le_card hs
  rw [card_union_of_disjoint (G.conflict s b)] at h
  have hb := G.free_bounds b
  simp only [mixed,e,quota,↓reduceIte]
  omega
end Frame
end
end RedAnchor

namespace RedAnchor
open Finset
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
namespace Frame
variable (G : Frame B I)

def change (s : I → Bool) (i : I) (k : I) := if k = i then !(s i) else s k

theorem unaffected {s : I → Bool} {i : I} {b : B} {j : Fin 8} {t : Bool}
    (h : (b,j) ∉ G.T i) :
    j ∈ G.mono (change s i) b t ↔ j ∈ G.mono s b t := by
  simp only [mono,mem_filter]
  refine and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun hk => ?_
  have hki : k ≠ i := by
    rintro rfl
    exact h ((G.end_iff b j k).mp hk)
  simp [change,hki]

theorem no_change {s : I → Bool} {i : I} {b : B} (hn : b ∉ G.live i) (t : Bool) :
    G.mono (change s i) b t = G.mono s b t := by
  ext j
  by_cases h : (b,j) ∈ G.T i
  · have hf : j ∉ G.free b := fun hj => hn (G.live_of h hj)
    simp [mono,hf]
  · exact G.unaffected h

theorem lost {s : I → Bool} {i : I} {b : B} {j : Fin 8} (hj : (b,j) ∈ G.T i) :
    G.mono (change s i) b (s i) = (G.mono s b (s i)).erase j := by
  ext k
  by_cases hk : k = j
  · subst k
    have nope : j ∉ G.mono (change s i) b (s i) := by
      intro h
      have e := (mem_filter.mp h).2 i ((G.end_iff b j i).mpr hj)
      simp [change] at e
    simp [nope]
  · rw [G.unaffected (show (b,k) ∉ G.T i from fun hm => hk (G.unique hm hj))]
    simp [hk]

theorem new_opp {s : I → Bool} {i : I} {b : B} {j : Fin 8}
    (hj : (b,j) ∈ G.T i) (hf : j ∈ G.free b) :
    j ∈ G.mono (change s i) b (!(s i)) ↔ j ∉ G.mono s b (s i) := by
  obtain ⟨k,hki,hk⟩ := G.partner hj
  rw [mono,mem_filter,mono,mem_filter]
  simp only [hf, true_and, hk, forall_mem_insert, mem_singleton, forall_eq]
  simp only [change,hki,↓reduceIte]
  cases ha : s i <;> cases hb : s k <;> decide

theorem gain {s : I → Bool} {i : I} {b : B} {j : Fin 8}
    (hj : (b,j) ∈ G.T i) (hf : j ∈ G.free b) :
    G.mono (change s i) b (!(s i)) =
      if j ∈ G.mono s b (s i) then G.mono s b (!(s i))
      else insert j (G.mono s b (!(s i))) := by
  have nope : j ∉ G.mono s b (!(s i)) := by
    intro h
    have e := (mem_filter.mp h).2 i ((G.end_iff b j i).mpr hj)
    simp at e
  ext k
  by_cases hk : k = j
  · subst k
    rw [G.new_opp hj hf]
    by_cases h : j ∈ G.mono s b (s i) <;> simp [h,nope]
  · rw [G.unaffected (show (b,k) ∉ G.T i from fun hm => hk (G.unique hm hj))]
    split <;> simp [hk]

def gap (a b : ℕ) := a - b + (b-a)
def fee (s : I → Bool) (b : B) (t : Bool) :=
  gap (G.mono s b t).card (G.quota b t)
def cost (s : I → Bool) (b : B) :=
  G.fee s b true + G.fee s b false

theorem cost_pair (s : I → Bool) (b : B) (t : Bool) :
    G.cost s b = G.fee s b t + G.fee s b (!t) := by
  cases t <;> simp [cost,add_comm]

def risk (s : I → Bool) (i : I) (b : B) : Prop :=
  if G.pos i b ∈ G.mono s b (s i) then
    G.quota b (s i) < (G.mono s b (s i)).card
  else (G.mono s b (!(s i))).card < G.quota b (!(s i))

def danger (s : I → Bool) (i : I) := (G.live i).filter (G.risk s i)

theorem local_change (s : I → Bool) (i : I) (b : B) :
    G.cost (change s i) b + 2 * (if b ∈ G.danger s i then 1 else 0) =
      G.cost s b + (if b ∈ G.live i then 1 else 0) := by
  by_cases h : b ∈ G.live i
  · obtain ⟨hj,hf⟩ := G.at_live h
    have nope : G.pos i b ∉ G.mono s b (!(s i)) := by
      intro ha
      have e := (mem_filter.mp ha).2 i ((G.end_iff b _ i).mpr hj)
      simp at e
    rw [G.cost_pair _ b (s i),G.cost_pair s b (s i)]
    simp only [fee,G.lost hj,G.gain hj hf,danger,mem_filter,h,true_and,risk,↓reduceIte]
    by_cases hx : G.pos i b ∈ G.mono s b (s i)
    · have hp := card_pos.mpr (show (G.mono s b (s i)).Nonempty from ⟨_,hx⟩)
      simp only [hx,↓reduceIte,card_erase_of_mem hx,gap]
      split <;> omega
    · simp only [hx,↓reduceIte,erase_eq_of_notMem hx,card_insert_of_notMem nope,gap]
      split <;> omega
  · simp [cost,fee,G.no_change h,danger,h]
end Frame
end
end RedAnchor

namespace RedAnchor
open Finset
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
namespace Frame
variable (G : Frame B I)

def pen (s : I → Bool) (i : I) :=
  if s i then 0 else (G.fixed i).card
def potential (s : I → Bool) :=
  (∑ b, G.cost s b) + ∑ i, G.pen s i
def hits (s : I → Bool) (i : I) := (G.danger s i).card + G.pen s i

theorem flip_pen (s : I → Bool) (i : I) :
    (∑ k, G.pen (change s i) k) + 2 * G.pen s i =
      (∑ k, G.pen s k) + (G.fixed i).card := by
  have h : ∀ k ∈ (univ : Finset I), G.pen (change s i) k +
      (if k = i then 2 * G.pen s i else 0) =
      G.pen s k + (if k = i then (G.fixed i).card else 0) := by
    intro k _
    by_cases e : k = i
    · subst k
      cases ht : s i <;> simp [pen,change,ht,two_mul]
    · simp [pen,change,e]
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte] using
    sum_congr (s₁ := univ) rfl h

theorem count_if {α : Type} [Fintype α] (S : Finset α) [DecidableEq α] :
    (∑ b, if b ∈ S then 1 else 0) = S.card := by
  rw [← sum_filter]
  simp

theorem total_change (s : I → Bool) (i : I) :
    G.potential (change s i) + 2 * G.hits s i = G.potential s + 9 := by
  have h := sum_congr (s₁ := univ) rfl fun b _ => G.local_change s i b
  rw [sum_add_distrib,sum_add_distrib,←Finset.mul_sum,count_if,count_if] at h
  have h' := G.flip_pen s i
  have e := G.card_live i
  unfold potential hits
  omega

def Good (s : I → Bool) := ∀ i, G.hits s i ≤ 4

theorem prefer : ∃ s, G.Good s := by
  obtain ⟨s,_,h⟩ := exists_min_image (univ : Finset (I → Bool)) G.potential
    ⟨fun _ => true,mem_univ _⟩
  refine ⟨s,fun i => ?_⟩
  have hm := h (change s i) (mem_univ _)
  have e := G.total_change s i
  omega

theorem anchor {s : I → Bool} (hs : G.Good s) : s G.o = true := by
  have he := hs G.o
  cases h : s G.o
  · simp [hits,pen,h,fixed,G.nine] at he
  · rfl

def critical (s : I → Bool) (t : Bool) :=
  univ.filter fun i => s i = t ∧ G.hits s i = 4

theorem outside {s : I → Bool} (hs : G.Good s) {i : I} {t : Bool}
    (hi : i ∈ G.critical s t) : i ≠ G.o := by
  rintro rfl
  have e := (mem_filter.mp hi).2.2
  simp [hits,danger,live,rest,pen,G.anchor hs] at e
end Frame
end
end RedAnchor

namespace RedAnchor
open Finset
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
namespace Frame
variable (G : Frame B I)


def tight (s : I → Bool) (i : I) :=
  (G.danger s i).filter fun b => G.pos i b ∈ G.mixed s b

def capacity (t : Bool) (b : B) := G.quota b t + 2

def limit (s : I → Bool) (t : Bool) (b : B) :=
  if t then 2 else if 3 ≤ (G.mono s b false).card then 2 else 3

theorem same_or_mixed {s : I → Bool} {i : I} {b : B} {j : Fin 8} {t : Bool}
    (hi : s i = t) (hj : (b,j) ∈ G.T i) (hf : j ∈ G.free b) :
    j ∈ G.mono s b t ∨ j ∈ G.mixed s b := by
  by_cases h : j ∈ G.mono s b t
  · exact Or.inl h
  refine .inr (mem_sdiff.mpr ⟨hf,?_⟩)
  intro hv
  have hk : i ∈ G.ends b j := (G.end_iff _ _ _).mpr hj
  rcases mem_union.mp hv with hr | hb
  · have e := (mem_filter.mp hr).2 i hk
    rw [← hi,e] at h
    exact h hr
  · have e := (mem_filter.mp hb).2 i hk
    rw [← hi,e] at h
    exact h hb

theorem mixed_unique {s : I → Bool} {b : B} {j : Fin 8} {i k : I}
    (hi : (b,j) ∈ G.T i) (hk : (b,j) ∈ G.T k) (hs : s i = s k)
    (hm : j ∈ G.mixed s b) : i = k := by
  by_contra h
  obtain ⟨l,hli,e⟩ := G.partner hi
  have hk' := (G.end_iff b j k).mpr hk
  rw [e] at hk'
  obtain rfl := mem_singleton.mp ((mem_insert.mp hk').resolve_left (Ne.symm h))
  have r : j ∈ G.mono s b (s i) :=
    mem_filter.mpr ⟨(mem_sdiff.mp hm).1,by simp [e,hs]⟩
  apply (mem_sdiff.mp hm).2
  cases hsi : s i
  · rw [hsi] at r
    exact mem_union_right _ r
  · rw [hsi] at r
    exact mem_union_left _ r

theorem all_ends (s : I → Bool) (t : Bool) (b : B) :
    ((G.critical s t).filter (fun i => b ∈ G.danger s i)).card ≤ 2 * (G.free b).card := by
  calc
    _ ≤ ((G.free b).biUnion (G.ends b)).card := by
      apply card_le_card
      intro i hi
      have e := G.at_live (mem_filter.mp (mem_filter.mp hi).2).1
      exact mem_biUnion.mpr ⟨_,e.2,(G.end_iff _ _ _).mpr e.1⟩
    _ ≤ ∑ j ∈ G.free b, (G.ends b j).card := card_biUnion_le
    _ = _ := by simp [G.two_ends,mul_comm]

theorem restricted_ends (s : I → Bool) (t : Bool) (b : B) :
    ((G.critical s t).filter (fun i => b ∈ G.tight s i)).card ≤ (G.mixed s b).card := by
  apply card_le_card_of_injOn (fun i => G.pos i b)
  · intro i hi
    exact (mem_filter.mp (mem_filter.mp hi).2).2
  · intro i hi k hk eq
    obtain ⟨iS,bi⟩ := mem_filter.mp hi
    obtain ⟨kS,bk⟩ := mem_filter.mp hk
    obtain ⟨di,mi⟩ := mem_filter.mp bi
    obtain ⟨dk,_⟩ := mem_filter.mp bk
    have hv := (G.at_live (mem_filter.mp dk).1).1
    change G.pos i b = G.pos k b at eq
    rw [← eq] at hv
    exact G.mixed_unique (G.at_live (mem_filter.mp di).1).1 hv
      ((mem_filter.mp iS).2.1.trans (mem_filter.mp kS).2.1.symm) mi

theorem available {s : I → Bool} (hs : G.Good s) {t : Bool} {i : I}
    (hi : i ∈ G.critical s t) :
    (if t then 4 else 3) ≤ (G.danger s i).card := by
  have he : (G.fixed i).card ≤ 1 := G.simple _ _ (G.outside hs hi)
  obtain ⟨hc,hh⟩ := (mem_filter.mp hi).2
  simp only [hits,pen,hc] at hh
  cases t <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem enough {s : I → Bool} (hs : G.Good s) {t : Bool} {L : Finset I}
    (hL : L ⊆ G.critical s t) :
    4 * L.card ≤ (∑ i ∈ L, (G.danger s i).card) + 9 := by
  have h := G.fixed_sum L (fun _ hi => G.outside hs (hL hi))
  calc
    _ = ∑ _i ∈ L, (4 : ℕ) := by simp [mul_comm]
    _ ≤ ∑ i ∈ L, ((G.danger s i).card + (G.fixed i).card) := by
      apply sum_le_sum
      intro i hi
      have hx := (mem_filter.mp (hL hi)).2.2
      unfold hits pen at hx
      split at hx <;> omega
    _ ≤ _ := by rw [sum_add_distrib]; omega

structure Assigned (s : I → Bool) (t : Bool) (Z : I → Finset B) : Prop where
  yes : ∀ i ∈ G.critical s t, Z i ⊆ G.danger s i ∧ (Z i).card = 1
  no : ∀ i, i ∉ G.critical s t → Z i = ∅
  bound : ∀ b, ((G.critical s t).filter (fun i => b ∈ Z i)).card ≤ G.capacity t b ∧
    ((G.critical s t).filter (fun i => b ∈ Z i ∧ b ∈ G.tight s i)).card ≤ G.limit s t b

theorem assign {s : I → Bool} (hs : G.Good s) (t : Bool) :
    ∃ Z, G.Assigned s t Z := by
  suffices got : ∃ Z : I → Finset B,
      (∀ i ∈ G.critical s t, Z i ⊆ G.danger s i ∧ (Z i).card = 1) ∧
      (∀ i, i ∉ G.critical s t → Z i = ∅) ∧
      ∀ b, ((G.critical s t).filter (fun i => b ∈ Z i)).card ≤ G.capacity t b ∧
        ((G.critical s t).filter (fun i => b ∈ Z i ∧ b ∈ G.tight s i)).card ≤ G.limit s t b by
    obtain ⟨z,a,b,c⟩ := got
    exact ⟨z,a,b,c⟩
  apply ReserveSlots.allocate t (G.critical s t) (G.danger s) (G.tight s)
    (G.capacity t) (G.limit s t) (fun _ _ => filter_subset _ _) _
      (fun _ hi => G.available hs hi) (fun _ hL => G.enough hs hL)
  all_goals
    intro b
    have ha := G.all_ends s t b
    have he := G.restricted_ends s t b
    have hx := G.totals s b
    have hf := G.free_bounds b
    cases t <;> simp only [capacity,limit,quota,Bool.false_eq_true,↓reduceIte] at * <;>
      (try split_ifs) <;> first | omega | exact ⟨True.intro,by omega⟩
end Frame
end
end RedAnchor

namespace RedAnchor
open Finset
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
namespace Frame
variable (G : Frame B I)


def extra (s : I → Bool) (t : Bool) (Z : I → Finset B) (b : B) :=
  ((G.critical s t).filter (fun i => b ∈ Z i)).image (fun i => G.pos i b)

def kept (s : I → Bool) (t : Bool) (Z : I → Finset B) (b : B) :=
  ReserveLocal.keep (G.mono s b t) (G.mixed s b) (G.extra s t Z b)
    (G.quota b t) (G.quota b (!t) - (G.mono s b (!t)).card)

theorem extra_sub {s : I → Bool} {t : Bool} {Z : I → Finset B}
    (hZ : G.Assigned s t Z) (b : B) :
    G.extra s t Z b ⊆ G.mono s b t ∪ G.mixed s b := by
  intro j hj
  obtain ⟨i,h,rfl⟩ := mem_image.mp hj
  obtain ⟨hi,hb⟩ := mem_filter.mp h
  obtain ⟨ha,hf⟩ := G.at_live (mem_filter.mp ((hZ.yes i hi).1 hb)).1
  exact mem_union.mpr (G.same_or_mixed (mem_filter.mp hi).2.1 ha hf)

theorem extra_cap {s : I → Bool} {t : Bool} {Z : I → Finset B}
    (hZ : G.Assigned s t Z) (b : B) :
    (G.extra s t Z b).card ≤ G.capacity t b ∧
    (G.extra s t Z b ∩ G.mixed s b).card ≤ G.limit s t b := by
  refine ⟨card_image_le.trans (hZ.bound b).1,?_⟩
  apply le_trans _ (hZ.bound b).2
  apply le_trans _ (card_image_le (f := fun i => G.pos i b))
  apply card_le_card
  intro j hj
  obtain ⟨he,hm⟩ := mem_inter.mp hj
  obtain ⟨i,h,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hb⟩ := mem_filter.mp h
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hb,
    mem_filter.mpr ⟨(hZ.yes i hi).1 hb,hm⟩⟩,rfl⟩

theorem mixed_sub (s : I → Bool) (b : B) : G.mixed s b ⊆ G.free b :=
  fun _ h => (mem_sdiff.mp h).1

theorem separate (s : I → Bool) (b : B) (t : Bool) :
    Disjoint (G.mono s b t) (G.mixed s b) := by
  refine Finset.disjoint_left.mpr fun j hj hm => (mem_sdiff.mp hm).2 ?_
  cases t
  · exact mem_union_right _ hj
  · exact mem_union_left _ hj

theorem color_block {s : I → Bool} {Z : Bool → I → Finset B}
    (hz : ∀ t, G.Assigned s t (Z t)) (b : B) :
    ∃ a : Bool → Finset (Fin 8), (∀ t, (a t).card = 4) ∧
      (a true ∩ a false).card = 3 ∧
      (∀ j, j ∉ G.free b → j ∈ a true ∧ j ∈ a false) ∧
      (∀ j ∈ G.kept s true (Z true) b, j ∈ a true ∨ j ∈ a false) ∧
      (∀ j ∈ G.kept s false (Z false) b, j ∉ a true ∨ j ∉ a false) := by
  have p := G.extra_cap (hz true) b
  have q := G.extra_cap (hz false) b
  obtain ⟨hx,hy,cx,cy,ci⟩ := ReserveLocal.count _ _ _ _ _ _
    (G.conflict s b) (G.separate s b true) (G.separate s b false) (G.totals s b)
    (G.extra_sub (hz true) b) (G.extra_sub (hz false) b) p.1 q.1 p.2 q.2
  have hf := (G.free_bounds b).1
  refine ReserveBlock.color _ _ _ hf
    (hx.trans (union_subset (G.mono_sub s b true) (G.mixed_sub s b)))
    (hy.trans (union_subset (G.mono_sub s b false) (G.mixed_sub s b))) ?_ cy ci
  change _ + 3 ≤ (G.free b).card
  have hv : G.quota b true + 2 + 3 ≤ (G.free b).card := by
    simp only [quota,↓reduceIte]
    omega
  exact (Nat.add_le_add_right cx 3).trans hv

theorem protected_at {s : I → Bool} {t : Bool} {Z : I → Finset B}
    (hz : G.Assigned s t Z) {i : I} {b : B}
    (hi : s i = t) (hl : b ∈ G.live i)
    (safe : b ∉ G.danger s i \ Z i) : G.pos i b ∈ G.kept s t Z b := by
  obtain ⟨hj,hf⟩ := G.at_live hl
  by_cases hd : b ∈ G.danger s i
  · have hb : b ∈ Z i := by
      by_contra h; exact safe (mem_sdiff.mpr ⟨hd,h⟩)
    have hc : i ∈ G.critical s t := by
      by_contra h
      rw [hz.no i h] at hb
      exact notMem_empty _ hb
    exact mem_union_right _ (show G.pos i b ∈ G.extra s t Z b from
      mem_image.mpr ⟨i,mem_filter.mpr ⟨hc,hb⟩,rfl⟩)
  have h : ¬ G.risk s i b := fun x => hd (mem_filter.mpr ⟨hl,x⟩)
  rw [risk,hi] at h
  unfold kept ReserveLocal.keep
  apply mem_union_left
  split at h
  · rename_i hm
    apply mem_union_left
    rw [if_pos (le_of_not_gt h)]
    exact hm
  · rename_i hm
    apply mem_union_right
    rw [if_pos (Nat.sub_eq_zero_of_le (le_of_not_gt h))]
    exact (G.same_or_mixed hi hj hf).resolve_left hm
end Frame
end
end RedAnchor

namespace RedAnchor
open Finset
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
namespace Frame
variable (G : Frame B I)


abbrev Paint (B : Type) := B → Bool → Finset (Fin 8)

def vote (a : Paint B) (x : B × Fin 8) (t : Bool) :=
  decide (x.2 ∈ a x.1 t)
def wins (a : Paint B) (s : I → Bool) (i : I) :=
  (G.T i).filter fun x => vote a x true = s i ∧ vote a x false = s i
def loses (a : Paint B) (s : I → Bool) (i : I) :=
  (G.T i).filter fun x => vote a x true ≠ s i ∧ vote a x false ≠ s i
def pending (a : Paint B) (i : I) :=
  (G.T i).filter fun x => vote a x true ≠ vote a x false

structure Coloring (s : I → Bool) (Z : Bool → I → Finset B) (a : Paint B) : Prop where
  four : ∀ b t, (a b t).card = 4
  three : ∀ b, (a b true ∩ a b false).card = 3
  red : ∀ b j, j ∉ G.free b → j ∈ a b true ∧ j ∈ a b false
  left : ∀ b, ∀ j ∈ G.kept s true (Z true) b, j ∈ a b true ∨ j ∈ a b false
  right : ∀ b, ∀ j ∈ G.kept s false (Z false) b, j ∉ a b true ∨ j ∉ a b false

variable {G} {s : I → Bool} {Z : Bool → I → Finset B} {a : Paint B}

theorem o_full (hs : G.Good s) (ha : G.Coloring s Z a) : (G.wins a s G.o).card = 9 := by
  have h : G.wins a s G.o = G.T G.o := by
    apply filter_eq_self.mpr
    rintro ⟨b,j⟩ hj
    obtain ⟨x,y⟩ := ha.red b j (by simp [free,hj])
    simp [vote,x,y,G.anchor hs]
  rw [h,G.nine]

theorem unused (hs : G.Good s) (hz : ∀ t, G.Assigned s t (Z t)) (i : I) :
    (G.danger s i \ Z (s i) i).card + G.pen s i ≤ 3 := by
  have h := hs i
  unfold hits at h
  by_cases h4 : (G.danger s i).card + G.pen s i = 4
  · obtain ⟨sub,e⟩ := (hz (s i)).yes i (mem_filter.mpr ⟨mem_univ _,rfl,h4⟩)
    have hle := card_le_card sub
    rw [card_sdiff_of_subset sub,e]
    omega
  · have hl := card_le_card (show G.danger s i \ Z (s i) i ⊆ G.danger s i from
      fun _ h => (mem_sdiff.mp h).1)
    omega

theorem nonfixed {i : I} {b : B} {j : Fin 8}
    (hz : ∀ t, G.Assigned s t (Z t)) (ha : G.Coloring s Z a)
    (hl : (b,j) ∈ G.loses a s i) (hf : (b,j) ∉ G.T G.o) :
    b ∈ G.danger s i \ Z (s i) i := by
  obtain ⟨hp,x,y⟩ := mem_filter.mp hl
  by_contra hn
  have ht := G.protected_at (hz (s i)) (i := i) rfl
    (G.live_of hp (mem_filter.mpr ⟨mem_univ _,hf⟩)) hn
  rw [G.pos_eq hp] at ht
  cases hc : s i
  · rw [hc] at ht
    simp [vote,hc] at x y
    exact (ha.right b j ht).elim (· x) (· y)
  · rw [hc] at ht
    simp [vote,hc] at x y
    exact (ha.left b j ht).elim x y

theorem loss_bound (hs : G.Good s) (hz : ∀ t, G.Assigned s t (Z t))
    (ha : G.Coloring s Z a) (i : I) : (G.loses a s i).card ≤ 3 := by
  have hfree : (G.loses a s i \ G.T G.o).card ≤ (G.danger s i \ Z (s i) i).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨b,j⟩ h
      obtain ⟨x,y⟩ := mem_sdiff.mp h
      exact nonfixed hz ha x y
    · exact (G.inj i).mono (fun p h => (mem_filter.mp (mem_sdiff.mp h).1).1)
  have hfixed : (G.loses a s i ∩ G.T G.o).card ≤ G.pen s i := by
    unfold pen
    split
    · rename_i hr
      suffices G.loses a s i ∩ G.T G.o = ∅ by simp [this]
      apply eq_empty_of_forall_notMem
      rintro ⟨b,j⟩ h
      obtain ⟨hl,hf⟩ := mem_inter.mp h
      have hno := (mem_filter.mp hl).2.1
      have hyes := (ha.red b j (by simp [free,hf])).1
      simp [vote,hr,hyes] at hno
    · apply card_le_card
      intro p hp
      obtain ⟨hl,hf⟩ := mem_inter.mp hp
      exact mem_inter.mpr ⟨(mem_filter.mp hl).1,hf⟩
  have h := card_sdiff_add_card_inter (G.loses a s i) (G.T G.o)
  have hu := unused hs hz i
  omega

theorem possible (hs : G.Good s) (hz : ∀ t, G.Assigned s t (Z t))
    (ha : G.Coloring s Z a) (i : I) :
    6 - (G.wins a s i).card ≤ ((G.pending a i).image Prod.fst).card := by
  have h : G.T i ⊆ (G.wins a s i ∪ G.pending a i) ∪ G.loses a s i := by
    intro p hp
    by_cases e : vote a p true = vote a p false
    · by_cases v : vote a p true = s i
      · exact mem_union_left _ (mem_union_left _ (show p ∈ G.wins a s i from
          mem_filter.mpr ⟨hp,v,e.symm.trans v⟩))
      · exact mem_union_right _ (show p ∈ G.loses a s i from
          mem_filter.mpr ⟨hp,v,fun g => v (e.trans g)⟩)
    · exact mem_union_left _ (mem_union_right _ (show p ∈ G.pending a i from
          mem_filter.mpr ⟨hp,e⟩))
  have hin : Set.InjOn Prod.fst (↑(G.pending a i) : Set _) :=
    (G.inj i).mono (fun _ h => (mem_filter.mp h).1)
  rw [card_image_of_injOn hin]
  have hc := (card_le_card h).trans (card_union_le _ _)
  have hb := card_union_le (G.wins a s i) (G.pending a i)
  have hl := loss_bound hs hz ha i
  rw [G.nine] at hc
  omega

theorem construct (G : Frame B I) :
    ∃ (a : Paint B) (s : I → Bool), (∀ b t, (a b t).card = 4) ∧
      (∀ b, (a b true ∩ a b false).card = 3) ∧
      (∀ i, 6 - (G.wins a s i).card ≤ ((G.pending a i).image Prod.fst).card) ∧
      (G.wins a s G.o).card = 9 := by
  obtain ⟨s,hs⟩ := G.prefer
  choose Z hz using G.assign hs
  choose a h4 h3 red left right using G.color_block hz
  have ha : G.Coloring s Z a := ⟨h4,h3,red,left,right⟩
  exact ⟨a,s,h4,h3,possible hs hz ha,o_full hs ha⟩
end Frame
end
end RedAnchor

theorem OMA.solution : OMA.R_mo_93972_R2_H1_R1.H1 := by
  classical
  intro B I _ _ _ T hn hi ht hs
  by_cases h : Nonempty I
  · obtain ⟨o⟩ := h
    let G : RedAnchor.Frame B I := ⟨T,o,hn,hi,ht,hs⟩
    obtain ⟨a,s,h4,h3,hp,ho⟩ := G.construct
    refine ⟨a,s,h4,h3,hp,fun _ => ⟨o,?_⟩⟩
    change 6 - (G.wins a s G.o).card = 0
    rw [ho]
  · let c : Bool → Finset (Fin 8) :=
      fun t => if t then {0,1,2,3} else {0,1,2,4}
    have h4 : ∀ t, (c t).card = 4 := by decide
    have h3 : (c true ∩ c false).card = 3 := by decide
    exact ⟨fun _ => c,fun _ => true,fun _ => h4,fun _ => h3,
      fun i => False.elim (h ⟨i⟩),fun hi => False.elim (h hi)⟩
