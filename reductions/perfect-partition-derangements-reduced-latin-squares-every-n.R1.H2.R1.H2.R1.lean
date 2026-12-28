import OMAReductions.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1
import Mathlib

-- Reduction perfect-partition-derangements-reduced-latin-squares-every-n.R1.H2.R1.H2.R1 of step perfect-partition-derangements-reduced-latin-squares-every-n.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H2_R1

/- We work with packings (pairwise disjoint perfect sets). Both
hypotheses ask for a local increase by means of a pool of possibly
overlapping candidates. They concern different sizes of uncovered
sets. Neither one asks for a partition or a reserve.

A greedy bound turns counts of intersections into disjoint sets.
Use it first on a maximum packing of all derangements. Its uncovered
set X can be padded to the required size to obtain R.

To deal with a prescribed W, delete one of its perfect sets at a
time. Each deletion can destroy at most n-1 blocks. Maximize again
on the remaining rows. The new leave has constant cell counts and
at most (n-1)(n-2) elements. One layer is automatically a perfect
set, and the small-leave estimate rules out two or more layers.
This gives a single X that works for all allowed W. -/

open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
open Finset

/-- A packing of derangements with a large uncovered set and no
immediate addition. Seek a pool of candidate sets on the uncovered
rows and at most n² times the reserve size in donor blocks. It suffices
that the squared pool size beat the number of donors times the count
of intersecting ordered pairs, including the diagonal. -/
def H1 : Prop :=
  ∀ n : ℕ, 2^64 ≤ n →
  ∀ F : Finset (Finset (Equiv.Perm (Fin n))),
    (F : Set (Finset (Equiv.Perm (Fin n)))).PairwiseDisjoint id →
    (∀ P ∈ F, IsPerfectSet n P) →
    let L := D n \ F.biUnion id
    n^(n/4) < L.card →
    (∀ T, IsPerfectSet n T → ¬ T ⊆ L) →
    ∃ B ⊆ F, B.card ≤ n^2 * n^(n/4) ∧
      ∃ C : Finset (Finset (Equiv.Perm (Fin n))),
      (∀ P ∈ C, IsPerfectSet n P ∧ P ⊆ L ∪ B.biUnion id) ∧
      B.card * (∑ P ∈ C, (C.filter (fun U => ¬ Disjoint U P)).card) < C.card^2

/-- A tile-free leave of at most (n-2)(n-1) rows, with equal
multiplicity at every off-diagonal cell, next to a dense packing.
Ask only for evidence of one local increase, even when that would
leave further rows uncovered. -/
def H2 : Prop :=
  ∀ n : ℕ, 2^64 ≤ n →
  ∀ F : Finset (Finset (Equiv.Perm (Fin n))),
    (F : Set (Finset (Equiv.Perm (Fin n)))).PairwiseDisjoint id →
    (∀ P ∈ F, IsPerfectSet n P) →
    ∀ L ⊆ D n, Disjoint L (F.biUnion id) →
    (∀ T, IsPerfectSet n T → ¬ T ⊆ L) →
    ∀ k : ℕ, 2 ≤ k → k ≤ n-2 → L.card = k*(n-1) →
    (∀ i j : Fin n, i ≠ j → (L.filter (fun f => f i = j)).card = k) →
    let m := (D n \ (F.biUnion id ∪ L)).card
    m ≤ (n^12 + 1)*n^(n/4) → n^2 * m ≤ (D n).card →
    ∃ B ⊆ F, B.card ≤ n^2 * n^(n/4) ∧
      ∃ C : Finset (Finset (Equiv.Perm (Fin n))),
      (∀ P ∈ C, IsPerfectSet n P ∧ P ⊆ L ∪ B.biUnion id) ∧
      B.card * (∑ P ∈ C, (C.filter (fun U => ¬ Disjoint U P)).card) < C.card^2

section Capacity

/- The last 2a factors give at least m^(2a) derangements when
m = n-2a. Take a = n/4+16 to pay for the density requirement
as well as the size of the reserve. -/
private lemma der_step (m : ℕ) (h : 1 ≤ m) :
    m * numDerangements m ≤ numDerangements (m+1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [numDerangements.eq_3]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

private lemma one_der (m : ℕ) (h : 2 ≤ m) : 1 ≤ numDerangements m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    exact le_trans (Nat.mul_le_mul (show 1 ≤ n by omega) ih) (der_step n (by omega))

private lemma power_der (m : ℕ) (h : 2 ≤ m) (k : ℕ) : m^k ≤ numDerangements (m+k) := by
  induction k with
  | zero => simpa using one_der m h
  | succ k ih =>
    rw [pow_succ', ← Nat.add_assoc]
    exact (Nat.mul_le_mul (Nat.le_add_right _ k) ih).trans (der_step (m+k) (by omega))

private lemma reserve_room (n : ℕ) (hn : 128 ≤ n) :
    n^2 * ((n^12+1) * n^(n/4)) ≤ (D n).card := by
  let a := n/4+16
  let m := n-2*a
  have bm : 4 ≤ m := by unfold m a; omega
  have ln : n ≤ 4*m := by unfold m a; omega
  have le : n ≤ m^2 := ln.trans (by rw [pow_two]; exact Nat.mul_le_mul_right m bm)
  have e := Nat.pow_le_pow_left le a
  rw [← pow_mul] at e
  unfold D
  rw [Set.toFinset_card, card_derangements_eq_numDerangements, Fintype.card_fin]
  have b := power_der m (by omega) (2*a)
  rw [show m + 2*a = n by unfold m a; omega] at b
  have g : n^12 + 1 ≤ n^14 := by
    have r : 1 ≤ n^12 := Nat.one_le_pow _ _ (by omega)
    have t : 2 ≤ n^2 := by nlinarith
    calc
      _ ≤ n^12 * 2 := by omega
      _ ≤ n^12 * n^2 := Nat.mul_le_mul_left _ t
      _ = n^14 := (pow_add n 12 2).symm
  calc
    _ ≤ n^2 * (n^14 * n^(n/4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g)
    _ = n^a := by rw [← mul_assoc, ← pow_add, ← pow_add, show 2+14+n/4=a by unfold a; omega]
    _ ≤ _ := e.trans b

private lemma capacity (n : ℕ) (hn : 128 ≤ n) : n^(n/4) ≤ (D n).card := by
  refine le_trans ?_ (reserve_room n hn)
  rw [← mul_assoc]
  exact Nat.le_mul_of_pos_left _ (by
    have : 0 < n := by omega
    positivity)

end Capacity

/- Arithmetic for the greedy independent set bound. Removing d
vertices of degree at least d (counting self) accounts
for at least d² directed intersections. -/
private lemma combine_bound (m a e d f : ℕ) (hm : m^2 ≤ a*e)
    (hf : e + d^2 ≤ f) : (m+d)^2 ≤ (a+1)*f := by
  have h : 2*m*d ≤ e + a*d^2 := by
    by_cases ha : a = 0
    · subst a
      simp at hm
      simp [hm]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ha)
    zify at hm ⊢
    nlinarith [sq_nonneg ((m : ℤ) - (a : ℤ)*d)]
  nlinarith [Nat.mul_le_mul_left (a+1) hf]

variable {α : Type} [DecidableEq α]

private def blocked (C : Finset (Finset α)) (T : Finset α) :=
  C.filter (fun U => ¬Disjoint U T)

private def pairs (C : Finset (Finset α)) := ∑ T ∈ C, (blocked C T).card

private lemma pairs_cut (C B : Finset (Finset α)) (hB : B ⊆ C)
    (hd : ∀ T ∈ B, B.card ≤ (blocked C T).card) :
    pairs (C \ B) + B.card^2 ≤ pairs C := by
  unfold pairs
  rw [← sum_sdiff hB]
  apply Nat.add_le_add
  · exact sum_le_sum fun T _ => card_le_card (filter_subset_filter _ sdiff_subset)
  · calc
      _ = ∑ _T ∈ B, B.card := by simp [pow_two]
      _ ≤ _ := sum_le_sum hd

private def apart (A : Finset (Finset α)) : Prop := (A : Set (Finset α)).PairwiseDisjoint id

private lemma apart_insert (A : Finset (Finset α)) (x : Finset α) (hA : apart A)
    (hx : ∀ U ∈ A, Disjoint U x) : apart (insert x A) := by
  intro p hp q hq ne
  rcases mem_insert.mp hp with hp'|hp'
  · subst p
    exact (hx q ((mem_insert.mp hq).resolve_left (Ne.symm ne))).symm
  rcases mem_insert.mp hq with hq'|hq'
  · subst q
    exact hx p hp'
  exact hA hp' hq' ne

/- Pick a set with the fewest neighbors. Discard its closed
neighborhood and recurse. If the remaining pool has m members,
e ordered intersections and a pairwise disjoint subfamily of size a,
then m² ≤ a e.
The preceding inequalities give the bound before the deletion. -/
private lemma thin_pool (C : Finset (Finset α)) (hne : ∀ T ∈ C, T.Nonempty) :
    ∃ A ⊆ C, apart A ∧ C.card^2 ≤ A.card * pairs C := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl|hn
    · refine ⟨∅, Subset.rfl, ?_, by simp⟩
      simp [apart]
    obtain ⟨x, hx, small⟩ := exists_min_image C (fun T => (blocked C T).card) hn
    let B := blocked C x
    have hB : B ⊆ C := filter_subset _ _
    have hxb : x ∈ B := by
      obtain ⟨v, hv⟩ := hne x hx
      exact mem_filter.mpr ⟨hx, fun z => disjoint_left.mp z hv hv⟩
    obtain ⟨A, sub, pa, cost⟩ := ih (C \ B) (sdiff_ssubset hB ⟨x, hxb⟩)
      (fun T hT => hne T (mem_sdiff.mp hT).1)
    have ax : x ∉ A := fun t => (mem_sdiff.mp (sub t)).2 hxb
    refine ⟨insert x A, insert_subset hx (Subset.trans sub sdiff_subset),
      apart_insert _ _ pa ?_, ?_⟩
    · intro U hU
      obtain ⟨hu, hu'⟩ := mem_sdiff.mp (sub hU)
      by_contra bad
      exact hu' (mem_filter.mpr ⟨hu, bad⟩)
    · rw [card_insert_of_notMem ax]
      have bound := combine_bound _ _ _ _ _ cost
        (pairs_cut C B hB fun T hT => small T (hB hT))
      rw [card_sdiff_add_card_eq_card hB] at bound
      exact bound

private lemma enough (C : Finset (Finset α)) (k : ℕ) (hne : ∀ T ∈ C, T.Nonempty)
    (h : k * pairs C < C.card^2) :
    ∃ A ⊆ C, apart A ∧ k < A.card := by
  obtain ⟨A, ha, hpa, bound⟩ := thin_pool C hne
  exact ⟨A, ha, hpa, lt_of_not_ge fun le =>
    (not_lt_of_ge (bound.trans (Nat.mul_le_mul_right _ le))) h⟩

private def cover (A : Finset (Finset α)) := A.biUnion id

private lemma in_cover {A : Finset (Finset α)} {x : α} :
    x ∈ cover A ↔ ∃ P ∈ A, x ∈ P := mem_biUnion

private lemma below_cover {A : Finset (Finset α)} {P : Finset α} (h : P ∈ A) : P ⊆ cover A :=
  fun _ hx => in_cover.mpr ⟨P, h, hx⟩

private lemma cover_union (A B : Finset (Finset α)) :
    cover (A ∪ B) = cover A ∪ cover B := union_biUnion

private lemma cover_mono {A B : Finset (Finset α)} (h : A ⊆ B) : cover A ⊆ cover B := by
  intro x hx
  obtain ⟨P, hp, hu⟩ := in_cover.mp hx
  exact in_cover.mpr ⟨P, h hp, hu⟩

private lemma cover_disjoint {F B : Finset (Finset α)} (hf : apart F) (h : B ⊆ F) :
    Disjoint (cover (F \ B)) (cover B) := by
  rw [disjoint_left]
  intro x h1 h2
  obtain ⟨P, hp, hpx⟩ := in_cover.mp h1
  obtain ⟨Q, hq, hqx⟩ := in_cover.mp h2
  obtain ⟨u, v⟩ := mem_sdiff.mp hp
  have ne : P ≠ Q := fun e => v (e.symm ▸ hq)
  exact disjoint_left.mp (hf u (h hq) ne) hpx hqx

private lemma apart_union {A B : Finset (Finset α)} (a : apart A) (b : apart B)
    (h : Disjoint (cover A) (cover B)) : apart (A ∪ B) := by
  intro x hx y hy hxy
  rcases mem_union.mp hx with e|e <;> rcases mem_union.mp hy with f|f
  · exact a e f hxy
  · exact Disjoint.mono (below_cover e) (below_cover f) h
  · exact Disjoint.mono (below_cover e) (below_cover f) h.symm
  · exact b e f hxy

variable {n : ℕ}

private def good (F : Finset (Finset (Equiv.Perm (Fin n)))) : Prop :=
  apart F ∧ ∀ P ∈ F, IsPerfectSet n P

variable {F B A : Finset (Finset (Equiv.Perm (Fin n)))}
variable {T : Finset (Equiv.Perm (Fin n))}

private lemma good.mono (hf : good F) (hB : B ⊆ F) : good B :=
  ⟨fun _ hu _ hv => hf.1 (hB hu) (hB hv), fun P hp => hf.2 P (hB hp)⟩

private lemma good.union (hf : good F) (ha : good A)
    (dis : Disjoint (cover F) (cover A)) : good (F ∪ A) := by
  refine ⟨apart_union hf.1 ha.1 dis, ?_⟩
  intro P hp
  exact (mem_union.mp hp).elim (hf.2 P) (ha.2 P)

private lemma good.subset (hf : good F) : cover F ⊆ D n := by
  intro x hx
  obtain ⟨P, hp, hpx⟩ := in_cover.mp hx
  exact (hf.2 P hp).1 hpx

private lemma pos_tile (hn : 2 ≤ n) (ht : IsPerfectSet n T) : T.Nonempty :=
  card_pos.mp (by rw [ht.2.1]; omega)

private lemma good.size (hf : good F) : (cover F).card = F.card * (n-1) := by
  unfold cover
  rw [card_biUnion hf.1]
  calc
    _ = ∑ _P ∈ F, (n-1) := sum_congr rfl (fun P hp => (hf.2 P hp).2.1)
    _ = _ := by simp

private lemma good.tiles (hf : good F) (hn : 2 ≤ n) :
    ∃ Q : Finpartition (cover F), ∀ P ∈ Q.parts, IsPerfectSet n P := by
  have sub : ∀ P ∈ F, P ⊆ cover F := fun _ h => below_cover h
  have uniq : ∀ x ∈ cover F, ∃! P, P ∈ F ∧ x ∈ P := by
    intro x hx
    obtain ⟨P, hp, hpx⟩ := in_cover.mp hx
    refine ⟨P, ⟨hp, hpx⟩, ?_⟩
    rintro V ⟨hv, hvx⟩
    exact Finset.pairwiseDisjoint_iff.mp hf.1 hv hp ⟨x, mem_inter.mpr ⟨hvx, hpx⟩⟩
  have no : ∅ ∉ F := fun e => (pos_tile hn (hf.2 ∅ e)).ne_empty rfl
  exact ⟨Finpartition.ofExistsUnique F sub uniq no, hf.2⟩

private lemma good.disj (hf : good F) (hn : 2 ≤ n)
    (dis : Disjoint (cover F) (cover B)) : Disjoint F B := by
  rw [disjoint_left]
  intro P hx hy
  obtain ⟨x, hx'⟩ := pos_tile hn (hf.2 P hx)
  exact disjoint_left.mp dis (below_cover hx hx') (below_cover hy hx')

private lemma exactly_one (i j : Fin n) :
    (T.filter (fun f => f i = j)).card = 1 ↔ ∃! f, f ∈ T ∧ f i = j := by
  rw [card_eq_one]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, mem_filter.mp (by rw [hf]; exact mem_singleton_self f), ?_⟩
    intro g hg
    have h : g ∈ T.filter (fun f => f i = j) := mem_filter.mpr hg
    rwa [hf, mem_singleton] at h
  · rintro ⟨f, hf, u⟩
    refine ⟨f, ?_⟩
    ext g
    rw [mem_singleton, mem_filter]
    exact ⟨u g, fun e => e.symm ▸ hf⟩

/- In a packing each off-diagonal cell occurs once per block. -/
private lemma good.cell (hf : good F) (i j : Fin n) (ne : i ≠ j) :
    ((cover F).filter (fun f => f i = j)).card = F.card := by
  have dis : (F : Set (Finset (Equiv.Perm (Fin n)))).PairwiseDisjoint
      (fun P => (id P).filter (fun f => f i = j)) :=
    fun _ h1 _ h2 h => Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hf.1 h1 h2 h)
  rw [cover, filter_biUnion, card_biUnion dis]
  calc
    _ = ∑ _P ∈ F, 1 := sum_congr rfl fun P hp =>
      (exactly_one i j).mpr ((hf.2 P hp).2.2 i j ne)
    _ = _ := by simp

private lemma hit_subset (F : Finset (Finset (Equiv.Perm (Fin n))))
    (T : Finset (Equiv.Perm (Fin n))) :
    blocked F T ⊆ F := filter_subset _ _

private def pool (C : Finset (Finset (Equiv.Perm (Fin n)))) (k : ℕ) : Prop :=
  (∀ P ∈ C, IsPerfectSet n P) ∧ k * pairs C < C.card^2

private lemma pool.choose_set (hn : 2 ≤ n) {k : ℕ} (h : pool A k) :
    ∃ U ⊆ A, good U ∧ k < U.card := by
  obtain ⟨U, hu, dis, large⟩ := enough A k (fun T t => pos_tile hn (h.1 T t)) h.2
  exact ⟨U, hu, ⟨dis, fun T t => h.1 T (hu t)⟩, large⟩

private lemma replace_size (hf : good F) (hn : 2 ≤ n) (b : B ⊆ F)
    (d : Disjoint (cover (F \ B)) (cover A)) :
    ((F \ B) ∪ A).card + B.card = F.card + A.card := by
  rw [card_union_of_disjoint ((hf.mono sdiff_subset).disj hn d)]
  have e := card_sdiff_add_card_eq_card b
  omega

variable {S : Finset (Equiv.Perm (Fin n))}

private def optimal (S : Finset (Equiv.Perm (Fin n)))
    (F : Finset (Finset (Equiv.Perm (Fin n)))) : Prop :=
  good F ∧ cover F ⊆ S ∧ ∀ A, good A → cover A ⊆ S → A.card ≤ F.card

private lemma best (S : Finset (Equiv.Perm (Fin n))) : ∃ F, optimal S F := by
  classical
  let Z : Finset (Finset (Finset (Equiv.Perm (Fin n)))) :=
    univ.filter (fun A => good A ∧ cover A ⊆ S)
  have z : Z.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp [good, apart, cover]
  obtain ⟨F, hf, opt⟩ := exists_max_image Z card z
  obtain ⟨g, sub⟩ := (mem_filter.mp hf).2
  exact ⟨F, g, sub, fun A ha h => opt A (mem_filter.mpr ⟨mem_univ _, ha, h⟩)⟩

private lemma optimal.no_tile (o : optimal S F) (hn : 2 ≤ n) (ht : IsPerfectSet n T) :
    ¬ T ⊆ S \ cover F := by
  intro u
  have dis : Disjoint T (cover F) := Disjoint.mono_left u sdiff_disjoint
  have nt : T ∉ F := by
    intro h
    obtain ⟨x, hx⟩ := pos_tile hn ht
    exact disjoint_left.mp dis hx (below_cover h hx)
  have extra : good (insert T F) := by
    refine ⟨apart_insert _ _ o.1.1 (fun _ h => Disjoint.mono_left (below_cover h) dis.symm), ?_⟩
    intro P h
    rcases mem_insert.mp h with rfl | m
    · exact ht
    · exact o.1.2 P m
  have h := o.2.2 _ extra (by
    rw [show cover (insert T F) = T ∪ cover F by simp [cover]]
    exact union_subset (Subset.trans u sdiff_subset) o.2.1)
  rw [card_insert_of_notMem nt] at h
  omega

/- Remove B. Every candidate uses only these released rows and
previously uncovered rows. A sufficiently large independent
subfamily would increase the number of blocks in the packing. -/
private lemma optimal.no_upgrade (o : optimal S F) (hn : 2 ≤ n) (b : B ⊆ F) (p : pool A B.card)
    (av : ∀ T ∈ A, T ⊆ (S \ cover F) ∪ cover B) : False := by
  obtain ⟨U, hu, gu, big⟩ := p.choose_set hn
  have allowed : cover U ⊆ (S \ cover F) ∪ cover B := by
    intro x hx
    obtain ⟨T, ht, hxt⟩ := in_cover.mp hx
    exact av T (hu ht) hxt
  have ds : Disjoint (cover (F \ B)) (cover U) := by
    rw [disjoint_left]
    intro x hx hy
    rcases mem_union.mp (allowed hy) with e | e
    · exact (mem_sdiff.mp e).2 (cover_mono sdiff_subset hx)
    · exact disjoint_left.mp (cover_disjoint o.1.1 b) hx e
  have e := replace_size o.1 hn b ds
  have w : cover ((F \ B) ∪ U) ⊆ S := by
    rw [cover_union]
    exact union_subset (Subset.trans (cover_mono sdiff_subset) o.2.1)
      (Subset.trans allowed (union_subset sdiff_subset (Subset.trans (cover_mono b) o.2.1)))
  have z := o.2.2 _ ((o.1.mono sdiff_subset).union gu ds) w
  omega

/- Charge each block meeting T to a distinct row of T. -/
private lemma met_bound (hf : good F) (T : Finset (Equiv.Perm (Fin n))) :
    (blocked F T).card ≤ T.card := by
  classical
  have h : ∀ P ∈ blocked F T, ∃ x ∈ T, x ∈ P := by
    intro P hp
    have m := (mem_filter.mp hp).2
    rw [disjoint_left] at m
    push Not at m
    obtain ⟨x, hx, u⟩ := m
    exact ⟨x, u, hx⟩
  choose f tf pf using h
  let g : ↥(blocked F T) → ↥T := fun P => ⟨f P.val P.property, tf P.val P.property⟩
  apply card_le_card_of_injective (f:=g)
  intro P Q eq
  apply Subtype.ext
  have z : f P.val P.property = f Q.val Q.property := congrArg Subtype.val eq
  exact Finset.pairwiseDisjoint_iff.mp hf.1 (hit_subset _ _ P.property) (hit_subset _ _ Q.property)
    ⟨_, mem_inter.mpr ⟨pf P.val P.property, z.symm ▸ pf Q.val Q.property⟩⟩

private lemma hit_complement (F : Finset (Finset (Equiv.Perm (Fin n))))
    (T : Finset (Equiv.Perm (Fin n))) :
    cover (F \ blocked F T) ⊆ cover F \ T := by
  intro x hx
  refine mem_sdiff.mpr ⟨cover_mono sdiff_subset hx, ?_⟩
  intro t
  obtain ⟨P, hp, px⟩ := in_cover.mp hx
  obtain ⟨fp, out⟩ := mem_sdiff.mp hp
  exact out (mem_filter.mpr ⟨fp, fun d => disjoint_left.mp d px t⟩)

private lemma cell_diff (T S : Finset (Equiv.Perm (Fin n))) (h : T ⊆ S) (i j : Fin n) :
    ((S \ T).filter (fun f => f i = j)).card + (T.filter (fun f => f i = j)).card =
    (S.filter (fun f => f i = j)).card := by
  let p := fun f : Equiv.Perm (Fin n) => f i = j
  have e := card_union_of_disjoint
    (Disjoint.mono (filter_subset p (S \ T)) (filter_subset p T)
      (show Disjoint (S \ T) T from sdiff_disjoint))
  rw [← filter_union, sdiff_union_of_subset h] at e
  exact e.symm

/- Pack the old rows minus T as fully as possible. The untouched
blocks give a lower bound on the new packing size. The lost
multiplicity at each cell is the same, and a loss of one would
itself give a further perfect set. -/
private lemma small_leave (hf : good F) (ht : IsPerfectSet n T) (hs : T ⊆ cover F)
    (o : optimal (cover F \ T) A) (hn : 2 ≤ n) :
    let L := (cover F \ T) \ cover A
    L = ∅ ∨ ∃ k : ℕ, 2 ≤ k ∧ k ≤ n-2 ∧ L.card = k*(n-1) ∧
      ∀ i j : Fin n, i ≠ j → (L.filter (fun f => f i = j)).card = k := by
  let L := (cover F \ T) \ cover A
  have size : L.card + (A.card+1)*(n-1) = F.card*(n-1) := by
    have h := card_sdiff_add_card_eq_card hs
    have g := card_sdiff_add_card_eq_card o.2.1
    rw [ht.2.1, hf.size] at h
    rw [o.1.size] at g
    rw [Nat.add_mul, one_mul]
    unfold L
    omega
  have le : A.card + 1 ≤ F.card :=
    Nat.le_of_mul_le_mul_right (le_of_le_of_eq (Nat.le_add_left _ _) size) (by omega)
  let k := F.card - (A.card+1)
  have e : k + (A.card+1) = F.card := Nat.sub_add_cancel le
  have sc : L.card = k*(n-1) := by
    rw [← e, Nat.add_mul k] at size
    omega
  have small : k ≤ n-2 := by
    have b := met_bound hf T
    rw [ht.2.1] at b
    have u := o.2.2 _ (hf.mono sdiff_subset) (hit_complement F T)
    have r := card_sdiff_add_card_eq_card (hit_subset F T)
    omega
  have cell : ∀ i j : Fin n, i ≠ j → (L.filter (fun f => f i = j)).card = k := by
    intro i j ne
    have r := cell_diff T _ hs i j
    have s := cell_diff _ _ o.2.1 i j
    rw [hf.cell i j ne, (exactly_one i j).mpr (ht.2.2 i j ne)] at r
    rw [o.1.cell i j ne] at s
    unfold L
    omega
  by_cases low : k = 0
  · exact Or.inl (card_eq_zero.mp (by rw [sc, low, zero_mul]))
  by_cases one : k = 1
  · have tile : IsPerfectSet n L := by
      refine ⟨Subset.trans sdiff_subset (Subset.trans sdiff_subset hf.subset),
        by rw [sc, one, one_mul], ?_⟩
      intro i j ne
      exact (exactly_one i j).mp ((cell i j ne).trans one)
    exact (o.no_tile hn tile Subset.rfl).elim
  exact Or.inr ⟨k, by omega, small, sc, cell⟩

private lemma big_enough (h : 2^64 ≤ n) : 128 ≤ n := le_trans (by decide) h

private lemma near (first : H1) (n : ℕ) (big : 2^64 ≤ n) :
    ∃ F : Finset (Finset (Equiv.Perm (Fin n))), good F ∧
      (D n \ cover F).card ≤ n^(n/4) := by
  have hn : 2 ≤ n := le_trans (by decide) (big_enough big)
  obtain ⟨F, opt⟩ := best (D n)
  refine ⟨F, opt.1, ?_⟩
  by_contra! bad
  obtain ⟨B, b, _, C, hc, small⟩ := first n big F opt.1.1 opt.1.2 bad
    (fun _ ht => opt.no_tile hn ht)
  exact opt.no_upgrade hn b (A := C) ⟨fun P hp => (hc P hp).1, small⟩
    (fun P hp => (hc P hp).2)

private lemma remove_tile (second : H2) (big : 2^64 ≤ n) (hf : good F)
    (ht : IsPerfectSet n T) (sub : T ⊆ cover F)
    (bound : (D n \ (cover F \ T)).card ≤ (n^12+1)*n^(n/4)) :
    ∃ G, good G ∧ cover G = cover F \ T := by
  have hn : 2 ≤ n := le_trans (by decide) (big_enough big)
  obtain ⟨A, o⟩ := best (cover F \ T)
  let L := (cover F \ T) \ cover A
  have eq : cover A ∪ L = cover F \ T := union_sdiff_of_subset o.2.1
  rcases small_leave hf ht sub o hn with empty|⟨k, lo, hi, size, cell⟩
  · change L = ∅ at empty
    rw [empty, union_empty] at eq
    exact ⟨A, o.1, eq⟩
  have lD : L ⊆ D n := Subset.trans sdiff_subset (Subset.trans sdiff_subset hf.subset)
  have joints : (D n \ (cover A ∪ L)).card ≤ (n^12+1)*n^(n/4) := by rwa [eq]
  have dens := (Nat.mul_le_mul_left (n^2) joints).trans (reserve_room n (big_enough big))
  obtain ⟨B, hb, _, C, hc, cost⟩ := second n big A o.1.1 o.1.2 L lD sdiff_disjoint
    (fun _ ht => o.no_tile hn ht) k lo hi size cell joints dens
  exact (o.no_upgrade hn hb (A := C) ⟨fun P hp => (hc P hp).1, cost⟩
    (fun P hp => (hc P hp).2)).elim

private lemma missing_bound {S U : Finset (Equiv.Perm (Fin n))}
    (few : (D n \ S).card ≤ n^(n/4)) (budget : U.card ≤ n^12*n^(n/4)) :
    (D n \ (S \ U)).card ≤ (n^12+1)*n^(n/4) := by
  have sub : D n \ (S \ U) ⊆ U ∪ (D n \ S) := by
    intro x hx
    obtain ⟨dx, sx⟩ := mem_sdiff.mp hx
    by_cases m : x ∈ U
    · exact mem_union_left _ m
    · exact mem_union_right _ (mem_sdiff.mpr ⟨dx, fun h => sx (mem_sdiff.mpr ⟨h, m⟩)⟩)
  rw [Nat.add_mul, one_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add budget few))

/- At an intermediate stage, only the initial uncovered set
and the prescribed blocks already removed count toward the budget.
Repacking does not consume any additional rows. -/
private lemma remove_family (second : H2) (big : 2^64 ≤ n) (hf : good F)
    (few : (D n \ cover F).card ≤ n^(n/4)) (ha : good A)
    (sub : cover A ⊆ cover F) (budget : (cover A).card ≤ n^12*n^(n/4)) :
    ∃ G, good G ∧ cover G = cover F \ cover A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨F, hf, by simp [cover]⟩
  | @insert T A fresh ih =>
    have sA : A ⊆ insert T A := subset_insert _ _
    have sc := cover_mono sA
    obtain ⟨G, hg, eq⟩ := ih (ha.mono sA) (Subset.trans sc sub) ((card_le_card sc).trans budget)
    have t : T ∈ insert T A := mem_insert_self _ _
    have avail : T ⊆ cover G := by
      rw [eq]
      intro x hx
      refine mem_sdiff.mpr ⟨sub (below_cover t hx), ?_⟩
      intro h
      obtain ⟨P, hp, hpx⟩ := in_cover.mp h
      have ne : T ≠ P := fun e => fresh (e.symm ▸ hp)
      exact disjoint_left.mp (ha.1 t (sA hp) ne) hx hpx
    have diff : cover G \ T = cover F \ cover (insert T A) := by
      have ci : cover (insert T A) = T ∪ cover A := by simp [cover]
      rw [eq, ci]
      ext x
      simp only [mem_sdiff, mem_union]
      tauto
    have lim : (D n \ (cover G \ T)).card ≤ (n^12+1)*n^(n/4) := by
      rw [diff]
      exact missing_bound few budget
    obtain ⟨L, hl, e⟩ := remove_tile second big hg (ha.2 T t) avail lim
    exact ⟨L, hl, e.trans diff⟩

private lemma parts_packing {W : Finset (Equiv.Perm (Fin n))} (Q : Finpartition W)
    (hq : ∀ P ∈ Q.parts, IsPerfectSet n P) : good Q.parts ∧ cover Q.parts = W := by
  refine ⟨⟨supIndep_iff_pairwiseDisjoint.mp Q.supIndep, hq⟩, ?_⟩
  ext x
  rw [in_cover]
  constructor
  · rintro ⟨P, hp, hx⟩
    exact Q.le hp hx
  · intro hx
    exact (Q.existsUnique_mem hx).exists

theorem main : H1 → H2 → OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1.H2 := by
  intro first second n big
  have hn : 2 ≤ n := le_trans (by decide) (big_enough big)
  obtain ⟨F, hf, few⟩ := near first n big
  let X := D n \ cover F
  have hX : X ⊆ D n := sdiff_subset
  obtain ⟨R, hXR, rD, sz⟩ := exists_subsuperset_card_eq hX few (capacity n (big_enough big))
  refine ⟨R, rD, sz, ?_⟩
  rintro W wD dis budget ⟨Q, hq⟩
  obtain ⟨ha, eq⟩ := parts_packing Q hq
  have w : W ⊆ cover F := by
    intro x hx
    by_contra bad
    exact disjoint_left.mp dis hx (hXR (mem_sdiff.mpr ⟨wD hx, bad⟩))
  rw [sz] at budget
  obtain ⟨G, hg, e⟩ := remove_family second big hf few ha (by rwa [eq]) (by rwa [eq])
  have goal : D n \ (W ∪ X) = cover G := by
    rw [e, eq]
    ext x
    simp only [X, mem_sdiff, mem_union]
    have h : x ∈ cover F → x ∈ D n := fun hx => hf.subset hx
    tauto
  refine ⟨X, hXR, ?_⟩
  rw [goal]
  exact hg.tiles hn

end OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H2_R1
