import OMAReductions.R_mo_194281_R1_H2_R2
import Mathlib

-- Reduction mo-194281.R1.H2.R2.H2.R1 of step mo-194281.R1.H2.R2.H2
-- Credit: @czm111111
-- Source: https://mathoverflow.net/questions/194281

/-!
A cover-specific scale criterion for disjoint tail boxes.
At coordinate n and height h, split off the singletons below h, keeping
[h,ω] as one cell. Equality of truncated coordinates, modulo finitely
many exceptions, defines the partition at a level. An eventual increase
of heights refines partitions. Stop at the first level subordinate to
the cover at each point. The bounds need only work locally for this
cover, rather than dominate every function in ℕ^ℕ.
-/

namespace OMA.R_mo_194281_R1_H2_R2_H2_R1

open OMA.S_mo_194281

private lemma cut_basic (h : ℕ) (x : WithTop ℕ) :
    IsBasic {y : WithTop ℕ | min y h = min x h} := by
  rcases lt_or_ge x (h : WithTop ℕ) with hx | hx
  · obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hx.trans (WithTop.coe_lt_top h)))
    left
    refine ⟨m, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, min_eq_left hx.le]
    constructor
    · intro he
      rcases le_total y (h : WithTop ℕ) with hy | hy
      · rwa [min_eq_left hy] at he
      · rw [min_eq_right hy] at he
        exact (ne_of_lt hx he.symm).elim
    · rintro rfl
      exact min_eq_left hx.le
  · right
    refine ⟨h, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, min_eq_right hx, min_eq_right_iff]

private lemma lower_cut {m k : ℕ} (h : m ≤ k) {x y : WithTop ℕ}
    (e : min x k = min y k) : min x m = min y m := by
  have q := congrArg (fun z => min z (m : WithTop ℕ)) e
  have hh : (m : WithTop ℕ) ≤ (k : WithTop ℕ) := WithTop.coe_le_coe.mpr h
  simpa only [min_assoc, min_eq_right hh] using q

private lemma nested {f g : ℕ → ℕ} (h : ∃ N, ∀ n ≥ N, f n ≤ g n)
    {x y z : ℕ → WithTop ℕ}
    (hx : ∃ N, ∀ n ≥ N, min (z n) (f n) = min (x n) (f n))
    (hy : ∃ N, ∀ n ≥ N, min (z n) (g n) = min (y n) (g n)) :
    {w : ℕ → WithTop ℕ | ∃ N, ∀ n ≥ N, min (w n) (g n : WithTop ℕ) = min (y n) (g n)} ⊆
    {w : ℕ → WithTop ℕ | ∃ N, ∀ n ≥ N, min (w n) (f n : WithTop ℕ) = min (x n) (f n)} := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := hx
  obtain ⟨C,hC⟩ := hy
  rintro w ⟨D,hD⟩
  refine ⟨A+B+C+D, ?_⟩
  intro n hn
  exact (lower_cut (hA n (by omega))
    ((hD n (by omega)).trans (hC n (by omega)).symm)).trans (hB n (by omega))

/-- A recursion on the indexing well-order. All families indexed by
a proper initial segment are eventually bounded. -/
def H1 : Prop :=
  ∀ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I),
    (∀ a : I, ∀ u : Set.Iio a → ℕ → ℕ, ∃ v : ℕ → ℕ, ∀ j, ∃ N, ∀ n ≥ N, u j n ≤ v n) →
    ∀ e : I → ℕ → ℕ, ∃ g : I → ℕ → ℕ, (∀ a n, e a n ≤ g a n) ∧
      ∀ a b, a < b → ∃ N, ∀ n ≥ N, g a n ≤ g b n

/-- Only covers escaping every such local family of cut heights remain. -/
def H2 : Prop :=
  let tail (R : Set (ℕ → WithTop ℕ)) := ∃ U : ℕ → Set (WithTop ℕ),
    (∀ i, IsBasic (U i)) ∧ R = {y | ∃ N : ℕ, ∀ i, N ≤ i → y i ∈ U i}
  ∀ A : Set (Set (ℕ → WithTop ℕ)), (∀ R ∈ A, tail R) → ⋃₀ A = Set.univ →
    (¬ ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℕ),
      (∀ a : I, ∀ u : Set.Iio a → ℕ → ℕ, ∃ v : ℕ → ℕ, ∀ j, ∃ N, ∀ n ≥ N, u j n ≤ v n) ∧
      ∀ x : ℕ → WithTop ℕ, ∃ a : I, ∃ R ∈ A, ∀ y : ℕ → WithTop ℕ,
        (∃ N, ∀ n ≥ N, min (y n) (e a n) = min (x n) (e a n)) → y ∈ R) →
    ∃ T : Set (Set (ℕ → WithTop ℕ)), (∀ R ∈ T, tail R) ∧ ⋃₀ T = Set.univ ∧
      (∀ R ∈ T, ∃ S ∈ A, R ⊆ S) ∧
      ∀ R ∈ T, ∀ S ∈ T, R ≠ S → Disjoint R S

theorem main : H1 → H2 → OMA.R_mo_194281_R1_H2_R2.H2 := by
  classical
  intro hs hr A hA hcover
  apply Classical.byContradiction
  intro hfail
  obtain ⟨I, lo, wf, e, hb, hlocal⟩ := Classical.byContradiction
    (fun hn => hfail (hr A hA hcover hn))
  obtain ⟨g, hge, hg⟩ := hs I lo wf hb e
  let cell (x : ℕ → WithTop ℕ) (i : I) :=
    {y : ℕ → WithTop ℕ | ∃ N, ∀ n ≥ N, min (y n) (g i n) = min (x n) (g i n)}
  let good (x : ℕ → WithTop ℕ) := {i : I | ∃ R ∈ A, cell x i ⊆ R}
  have someGood (x) : (good x).Nonempty := by
    obtain ⟨a, R, hR, h⟩ := hlocal x
    refine ⟨a, R, hR, ?_⟩
    rintro y ⟨N,hN⟩
    exact h y ⟨N, fun n hn => lower_cut (hge a n) (hN n hn)⟩
  let level (x) := wellFounded_lt.min (good x) (someGood x)
  let picked (x) := cell x (level x)
  have href (x) : ∃ R ∈ A, picked x ⊆ R := wellFounded_lt.min_mem (good x) (someGood x)
  have hmono (i j : I) (h : i ≤ j) : ∃ N, ∀ n ≥ N, g i n ≤ g j n := by
    rcases h.eq_or_lt with rfl | h
    · exact ⟨0, fun _ _ => le_rfl⟩
    exact hg i j h
  have cmp (x y z) (hx : z ∈ picked x) (hy : z ∈ picked y)
      (h : level x ≤ level y) : picked x = picked y := by
    have hsub : picked y ⊆ picked x := nested (hmono _ _ h) hx hy
    have hnot : ¬ level x < level y := by
      obtain ⟨R,hR,hxR⟩ := href x
      have hsame : cell y (level x) ⊆ picked x := by
        apply nested (hmono (level x) (level x) le_rfl) hx
        obtain ⟨M,hM⟩ := hy
        obtain ⟨N,hN⟩ := hmono _ _ h
        exact ⟨M+N, fun n hn => lower_cut (hN n (by omega)) (hM n (by omega))⟩
      have q : level x ∈ good y := ⟨R,hR,hsame.trans hxR⟩
      exact wellFounded_lt.not_lt_min (good y) q
    exact Set.Subset.antisymm (nested (hmono _ _ (le_of_not_gt hnot)) hy hx) hsub
  apply hfail
  refine ⟨Set.range picked, ?_, ?_, ?_, ?_⟩
  · rintro R ⟨x,rfl⟩
    exact ⟨fun n => {y | min y (g (level x) n : WithTop ℕ) = min (x n) (g (level x) n)},
      fun n => cut_basic _ _, rfl⟩
  · apply Set.sUnion_eq_univ_iff.mpr
    intro x
    exact ⟨picked x, ⟨x,rfl⟩, 0, fun _ _ => rfl⟩
  · rintro R ⟨x,rfl⟩
    exact href x
  · rintro R ⟨x,rfl⟩ S ⟨y,rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro z hx hy
    apply hne
    rcases le_total (level x) (level y) with h | h
    · exact cmp x y z hx hy h
    · exact (cmp y x z hy hx h).symm

end OMA.R_mo_194281_R1_H2_R2_H2_R1
