import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.Hall.Basic

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H4.R2 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H4
-- Credit: @Aranduil

/-!
# Seven vertices of degree nine

Use the seven independent high vertices H as labels on the other 18 vertices.
In the absence of an independent exterior ten-set and an exterior vertex
whose whole neighbourhood is H, Hall's theorem pairs those 18 vertices.
Each high vertex sees one endpoint of every edge of this perfect matching.
The endpoints with at least four labels therefore give another independent
nine-set. Colouring the remaining nine vertices twice forces a lower bound
of 42 on their incidences with the two independent sets.

The hypotheses correspond to the ten-set, the common neighbourhood class
and the complementary pairs, respectively. The parent supplies the cut
inequality. Note #3213248 by @AvPrince26 suggested separating independent
ten-sets. The matching proof here uses minimal deficient subsets.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    H.card = 7 →
    ∀ I ⊆ Hᶜ, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card = 10 →
    let X := Hᶜ \ I
    let P := ∑ x ∈ X, (G.neighborFinset x ∩ H).card
    let Q := ∑ x ∈ I, (G.neighborFinset x ∩ X).card
    X.card = 8 → 44 ≤ P + Q →
    (∑ x ∈ I, G.degree x) + 2 * P = P + Q + 63 →
    2 * G.edgeFinset.card ≤ (∑ x ∈ I, G.degree x) + 127 →
    False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    H.card = 7 →
    let K := Hᶜ.filter fun v => G.neighborFinset v = H
    let T := Hᶜ \ K
    1 ≤ K.card → K.card ≤ 9 → T.card + K.card = 18 →
    (∀ y ∈ T, 1 ≤ (G.neighborFinset y ∩ H).card ∧ (G.neighborFinset y ∩ H).card ≤ 6) →
    (∀ I ⊆ T, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card + K.card ≤ 9) →
    False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    H.card = 7 →
    (∀ I ⊆ Hᶜ, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 9) →
    ∀ Y ⊆ Hᶜ, Y.card = 9 → ∀ f : Fin 25 → Fin 25, Set.InjOn f Y →
      Y.image f = Hᶜ \ Y → (∀ y ∈ Y, G.Adj y (f y)) →
      (∀ y ∈ Y, ∀ h ∈ H, G.Adj h (f y) ↔ ¬ G.Adj h y) →
    let s (x) := (G.neighborFinset x ∩ H).card
    let R := Hᶜ.filter fun x => 4 ≤ s x
    let X := Hᶜ \ R
    let P := ∑ x ∈ X, s x
    let Q := ∑ x ∈ R, (G.neighborFinset x ∩ X).card
    (∀ x ∈ Hᶜ, 1 ≤ s x ∧ s x ≤ 6) →
    R.card = 9 → X.card = 9 → (∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y) →
    42 ≤ P + Q → 17 ≤ P → Q ≤ P + 9 →
    False
/-- If Hall fails on one of the nine-sets, take a smallest deficient set U.
    A second independent nine-set I that misses a point of U can be enlarged:
    the neighbours of I ∩ U already use at least |I ∩ U| places outside I. -/
lemma matching_nine (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B X : Finset (Fin 25)) (sub : X ⊆ B)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (omitOne : ∀ x ∈ X, ∃ I ⊆ B, I.card = 9 ∧ x ∉ I ∧
        ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b)
    (small : ∀ I ⊆ B, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 9) :
    ∃ f : X → Fin 25, Function.Injective f ∧
        ∀ x : X, f x ∈ B \ X ∧ G.Adj x (f x) := by
  let R (x : Fin 25) := G.neighborFinset x ∩ (B \ X)
  let N (U : Finset (Fin 25)) := U.biUnion R
  have hall (J : Finset (Fin 25)) (jx : J ⊆ X) : J.card ≤ (N J).card := by
    by_contra! h
    let bad := X.powerset.filter fun S => (N S).card < S.card
    obtain ⟨U,hu,low⟩ := exists_min_image bad Finset.card
      ⟨J, mem_filter.mpr ⟨mem_powerset.mpr jx,h⟩⟩
    obtain ⟨hx,lt⟩ := mem_filter.mp hu
    have ux := mem_powerset.mp hx
    obtain ⟨x,xt⟩ := card_pos.mp (Nat.zero_lt_of_lt lt)
    obtain ⟨I,ib,ic,out,ii⟩ := omitOne x (ux xt)
    have enough : (U ∩ I).card ≤ (N (U ∩ I)).card := by
      by_contra! few
      have hb := low (U ∩ I)
        (mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans ux),few⟩)
      exact (not_lt_of_ge hb) (card_lt_card ⟨inter_subset_left,
        fun back => out (mem_inter.mp (back xt)).2⟩)
    have ns : N (U ∩ I) ⊆ N U := biUnion_subset_biUnion_of_subset_left R inter_subset_left
    have none : Disjoint (N (U ∩ I)) I := by
      refine disjoint_left.mpr fun y hy yi => ?_
      obtain ⟨z,hz,hy'⟩ := mem_biUnion.mp hy
      exact ii z (mem_inter.mp hz).2 y yi
        ((G.mem_neighborFinset z y).mp (mem_inter.mp hy').1)
    have count : (U ∩ I).card + (I ∩ N U).card ≤ (N U).card := by
      have dis := none.mono_right (show I ∩ N U ⊆ I from inter_subset_left)
      refine le_trans (Nat.add_le_add_right enough _) ?_
      rw [← card_union_of_disjoint dis]
      exact card_le_card (union_subset ns inter_subset_right)
    have sep (a) (ha : a ∈ U) (b) (hb : b ∈ I \ N U) : ¬ G.Adj a b := by
      intro e
      have bx : b ∉ X := fun hh => xi a (ux ha) b hh e
      exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨a,ha,mem_inter.mpr
        ⟨(G.mem_neighborFinset a b).mpr e,mem_sdiff.mpr ⟨ib (mem_sdiff.mp hb).1,bx⟩⟩⟩)
    have cap := small (U ∪ (I \ N U))
      (union_subset (ux.trans sub) (sdiff_subset.trans ib)) (by
        intro a ha b hb
        rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
        · exact xi a (ux ha) b (ux hb)
        · exact sep a ha b hb
        · exact fun e => sep b hb a ha e.symm
        · exact ii a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
    have size := card_union_add_card_inter U (I \ N U)
    have inc : (U ∩ (I \ N U)).card ≤ (U ∩ I).card :=
      card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
    have dst := card_sdiff_add_card_inter I (N U)
    omega
  have hm (S : Finset X) : S.card ≤ (S.biUnion (fun x : X => R x.val)).card := by
    have ss : S.image Subtype.val ⊆ X := by
      intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact v.property
    have he := hall _ ss
    unfold N at he
    rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at he
    exact he
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_exists_injective
    (fun x : X => R x.val)).mp hm
  exact ⟨f,inj,fun x => ⟨(mem_inter.mp (ok x)).2,
    (G.mem_neighborFinset _ _).mp (mem_inter.mp (ok x)).1⟩⟩

lemma decompose (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 25)) (sub : Y ⊆ X) (x : Fin 25) :
    (G.neighborFinset x ∩ Y).card + (G.neighborFinset x ∩ (X \ Y)).card =
      (G.neighborFinset x ∩ X).card := by
  have eq : (G.neighborFinset x ∩ Y) ∪ (G.neighborFinset x ∩ (X \ Y)) =
      G.neighborFinset x ∩ X := by
    rw [← inter_union_distrib_left,union_sdiff_of_subset sub]
  have sep : Disjoint (G.neighborFinset x ∩ Y) (G.neighborFinset x ∩ (X \ Y)) := by
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_inter.mp h').2).2 (mem_inter.mp h).2
  rw [← card_union_of_disjoint sep, eq]

/-- On eight or nine vertices a neighbourhood cut leaves at most four or five edges.
    The two tangent bounds below avoid division and square roots. -/
lemma nine_cut (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (X : Finset (Fin 25)) (size : X.card = 8 ∨ X.card = 9) :
    ∃ S ⊆ X, (∑ x ∈ S, (G.neighborFinset x ∩ S).card) +
        (∑ x ∈ X \ S, (G.neighborFinset x ∩ (X \ S)).card) ≤ (if X.card = 8 then 8 else 10) := by
  let d (x : Fin 25) := (G.neighborFinset x ∩ X).card
  let w := ∑ x ∈ X, d x
  by_contra! h
  have bound (v : Fin 25) (hv : v ∈ X) :
      (if X.card = 8 then 9 else 11) + 2 * (∑ x ∈ G.neighborFinset v ∩ X, d x) ≤ w := by
    let S := G.neighborFinset v ∩ X
    have sub : S ⊆ X := inter_subset_right
    have zero := inside_zero G S (fun a ha b hb =>
      independent_neighbors G tf v a (mem_inter.mp ha).1 b (mem_inter.mp hb).1)
    have split (U : Finset (Fin 25)) :
        (∑ x ∈ U, d x) = (∑ x ∈ U, (G.neighborFinset x ∩ S).card) +
          (∑ x ∈ U, (G.neighborFinset x ∩ (X \ S)).card) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => (decompose G X S sub x).symm
    have z := (sum_sdiff sub (f := d))
    rw [split (X \ S),sum_flip G (X \ S) S] at z
    have e := split S
    have c := h S sub
    change (if X.card = 8 then 9 else 11) + 2 * (∑ x ∈ S, d x) ≤ ∑ x ∈ X, d x
    split_ifs at * <;> omega
  have swap : (∑ v ∈ X, ∑ x ∈ G.neighborFinset v ∩ X, d x) = ∑ x ∈ X, d x * d x := by
    have f (v) : (∑ x ∈ G.neighborFinset v ∩ X, d x) =
        ∑ x ∈ X, if v ∈ G.neighborFinset x then d x else 0 := by
      have ex : X.filter (fun x => v ∈ G.neighborFinset x) = G.neighborFinset v ∩ X := by
        ext x
        simp only [mem_filter,mem_inter,mem_neighborFinset,adj_comm G v x,and_comm]
      rw [← sum_filter, ex]
    rw [sum_congr rfl (fun v _ => f v), sum_comm]
    exact sum_congr rfl fun x _ => by
      rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, smul_eq_mul]
  have a := sum_le_sum bound
  have b := sum_le_sum (s := X) (fun x _ =>
    show 4*d x ≤ d x*d x + 4 by nlinarith [sq_nonneg ((d x:ℤ)-2)])
  have c := sum_le_sum (s := X) (fun x _ =>
    show 6*d x ≤ d x*d x + 9 by nlinarith [sq_nonneg ((d x:ℤ)-3)])
  unfold w at a
  rcases size with size | size <;>
    simp only [sum_add_distrib, ← mul_sum, sum_const, size, smul_eq_mul,swap] at a b c <;>
      norm_num at a <;> omega

/-- Colour H and R oppositely. On the remaining vertices X use the
    preceding cut in both orientations. Every edge between X and its
    complement is lost in just one orientation. -/
lemma exterior_budget (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (H R : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (ri : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y)
    (sub : R ⊆ Hᶜ) (size : (Hᶜ \ R).card = 8 ∨ (Hᶜ \ R).card = 9)
    (cap : ∀ x ∈ Hᶜ, G.degree x ≤ 8)
    (wt : (∑ x ∈ H, G.degree x) = 63) :
    let X := Hᶜ \ R
    let P := ∑ x ∈ X, (G.neighborFinset x ∩ H).card
    let Q := ∑ x ∈ R, (G.neighborFinset x ∩ X).card
    (if X.card = 8 then 44 else 42) ≤ P + Q ∧
      Q + 63 ≤ P + 8*R.card ∧
      (∑ x ∈ R, G.degree x) + 2 * P = P + Q + 63 := by
  let X := Hᶜ \ R
  let s (x) := (G.neighborFinset x ∩ H).card
  let t (x) := (G.neighborFinset x ∩ X).card
  have move (U : Finset (Fin 25)) (ux : U ⊆ X) :
      89 + (∑ x ∈ U, G.degree x) ≤ G.edgeFinset.card + 2 * (∑ x ∈ U, s x) +
        (∑ x ∈ U, (G.neighborFinset x ∩ U).card) := by
    have d : Disjoint H U := disjoint_left.mpr fun _ h h' =>
      mem_compl.mp (mem_sdiff.mp (ux h')).1 h
    have z := move_bound G H hi bad ∅ U (empty_subset _) d
    simp only [wt,inter_empty,card_empty,mul_zero,add_zero,sum_empty,
      sum_add_distrib,← mul_sum] at z
    unfold s
    omega
  have split : (∑ x ∈ Hᶜ, s x) = 63 := by
    unfold s
    rw [sum_flip,← wt]
    refine sum_congr rfl fun x hx => ?_
    rw [inter_eq_left.mpr (all_outside G H hi x hx), card_neighborFinset_eq_degree]
  have rs : (∑ x ∈ R, G.degree x) = (∑ x ∈ R, s x) + (∑ x ∈ R, t x) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have dis : G.neighborFinset x ∩ R = ∅ :=
      disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun y hy h => ri x hx y h
        ((G.mem_neighborFinset x y).mp hy))
    have v := decompose G Hᶜ R sub x
    rw [dis,card_empty,zero_add] at v
    unfold t X s
    rw [v,← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter,card_neighborFinset_eq_degree]
  have maxR : (∑ x ∈ R, G.degree x) ≤ 8*R.card := by
    have lim := sum_le_sum (s := R) (fun x hx => cap x (sub hx))
    simpa only [sum_const,smul_eq_mul,mul_comm] using lim
  obtain ⟨S,ss,loss⟩ := nine_cut G tf X size
  have a := move S ss
  have b := move (X \ S) sdiff_subset
  have cs := sum_sdiff sub (f := s)
  have cd := sum_sdiff sub (f := fun x => G.degree x)
  have z := sum_add_sum_compl H (fun x => G.degree x)
  rw [sum_degrees_eq_twice_card_edges,wt] at z
  have xs := sum_sdiff ss (f := s)
  have xd := sum_sdiff ss (f := fun x => G.degree x)
  change (if X.card = 8 then 44 else 42) ≤ (∑ x ∈ X, s x) + (∑ x ∈ R, t x) ∧
    (∑ x ∈ R, t x) + 63 ≤ (∑ x ∈ X, s x) + 8*R.card ∧
    (∑ x ∈ R, G.degree x) + 2 * (∑ x ∈ X, s x) =
     (∑ x ∈ X, s x) + (∑ x ∈ R, t x) + 63
  dsimp only [X] at *
  split_ifs at * <;> omega

/-- A common neighbour of all seven high vertices cannot have an
    exterior neighbour z. The degree-eight budget gives d(z) = 3.
    The two other neighbours of z must cover fourteen distinct points. -/
lemma common_seven (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (top : G.edgeFinset.card ≤ 99)
    (mind : ∀ x, 3 ≤ G.degree x)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (lim : ∀ x, G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)
    (H : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (size : H.card = 7) (cap : ∀ y ∈ Hᶜ, G.degree y ≤ 8)
    (wt : (∑ x ∈ H, G.degree x) = 63)
    (x : Fin 25) (xc : x ∈ Hᶜ) (all : H ⊆ G.neighborFinset x) :
    G.neighborFinset x = H := by
  by_contra miss
  obtain ⟨z,zx,zh⟩ := Set.not_subset.mp (show ¬ (G.neighborFinset x : Set (Fin 25)) ⊆ H from
    fun h => miss (Subset.antisymm h all))
  change z ∈ G.neighborFinset x at zx
  change z ∉ H at zh
  have eq : insert z H = G.neighborFinset x := eq_of_subset_of_card_le
    (insert_subset zx all) (by
      rw [card_insert_of_notMem zh,size,card_neighborFinset_eq_degree]
      exact cap x xc)
  have ex : G.degree x = 8 := by
    rw [← card_neighborFinset_eq_degree,← eq,card_insert_of_notMem zh,size]
  have ez : G.degree z = 3 := by
    have hh := lim x ex
    rw [← eq, sum_insert zh,wt] at hh
    have := mind z
    omega
  have xz := (G.mem_neighborFinset z x).mpr ((G.mem_neighborFinset x z).mp zx).symm
  let U := (G.neighborFinset z).erase x
  let T := (G.neighborFinset x ∪ G.neighborFinset z)ᶜ
  have us : U ⊆ G.neighborFinset z := erase_subset _ _
  have uc : U.card = 2 := by
    unfold U
    rw [card_erase_of_mem xz,card_neighborFinset_eq_degree,ez]
  have sep : Disjoint (G.neighborFinset x) (G.neighborFinset z) := by
    refine disjoint_left.mpr fun y yx yz => ?_
    exact independent_neighbors G tf x z zx y yx ((G.mem_neighborFinset z y).mp yz)
  have tc : T.card = 14 := by
    unfold T
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint sep,
      card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,ex,ez]
  have hu : Disjoint H U := sep.mono all us
  have cover : T ⊆ U.biUnion (fun y => G.neighborFinset y ∩ T) := by
    intro w hw
    have n : w ∉ G.neighborFinset x ∪ G.neighborFinset z := mem_compl.mp hw
    obtain ⟨v,zv,wv⟩ := sat z w (fun e => n (mem_union_left _ (e ▸ zx)))
      (fun e => n (mem_union_right _ ((G.mem_neighborFinset _ _).mpr e)))
    have ne : v ≠ x := fun e => n (mem_union_left _ ((G.mem_neighborFinset _ _).mpr
      (show G.Adj x w from e ▸ wv.symm)))
    exact mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨ne,(G.mem_neighborFinset _ _).mpr zv⟩,
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wv.symm,hw⟩⟩
  have lo := (card_le_card cover).trans card_biUnion_le
  have bound (y) (hy : y ∈ U) :
      (G.neighborFinset y ∩ T).card + 1 + (G.neighborFinset y ∩ H).card ≤ G.degree y := by
    have yz := (G.mem_neighborFinset y z).mpr ((G.mem_neighborFinset z y).mp (us hy)).symm
    have dis : Disjoint (G.neighborFinset y ∩ T) (G.neighborFinset y ∩ insert z H) := by
      rw [eq]
      exact disjoint_left.mpr fun w h h' => mem_compl.mp (mem_inter.mp h).2
        (mem_union_left _ (mem_inter.mp h').2)
    have neg : z ∉ G.neighborFinset y ∩ H := fun h => zh (mem_inter.mp h).2
    have e : G.neighborFinset y ∩ insert z H = insert z (G.neighborFinset y ∩ H) := by
      ext w
      simp only [mem_insert,mem_inter]
      by_cases hw : w = z
      · simp [hw,yz]
      · simp [hw]
    have lim' := card_le_card (union_subset (show G.neighborFinset y ∩ T ⊆ G.neighborFinset y
      from inter_subset_left) (show G.neighborFinset y ∩ insert z H ⊆ G.neighborFinset y
      from inter_subset_left))
    rw [card_union_of_disjoint dis,e,card_insert_of_notMem neg,card_neighborFinset_eq_degree] at lim'
    omega
  have upper := sum_le_sum (s := U) (fun y hy => cap y
    (mem_compl.mpr (fun k => disjoint_left.mp hu k hy)))
  have count := sum_le_sum bound
  have ui : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b :=
    fun a ha b hb => independent_neighbors G tf z a (us ha) b (us hb)
  have cut := move_bound G H hi bad ∅ U (empty_subset _) hu
  simp only [wt,inter_empty,card_empty,mul_zero,add_zero,sum_empty,sum_add_distrib,
    ← mul_sum,inside_zero G U ui] at cut
  simp only [sum_add_distrib,sum_const,uc,smul_eq_mul] at count upper
  omega

lemma complementary_pairs (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (H : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (size : H.card = 7) (nine : ∀ a ∈ H, G.degree a = 9)
    (miss : ∀ x ∈ Hᶜ, ∃ h ∈ H, ¬ G.Adj h x)
    (small : ∀ I ⊆ Hᶜ, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 9) :
    ∃ X ⊆ Hᶜ, X.card = 9 ∧ ∃ f : Fin 25 → Fin 25, Set.InjOn f X ∧
      X.image f = Hᶜ \ X ∧ (∀ x ∈ X, G.Adj x (f x)) ∧
      ∀ x ∈ X, ∀ h ∈ H, G.Adj h (f x) ↔ ¬ G.Adj h x := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.card by omega)
  let X := G.neighborFinset a
  have sub : X ⊆ Hᶜ := all_outside G H hi a ha
  have xc : X.card = 9 := (card_neighborFinset_eq_degree G a).trans (nine a ha)
  have avoid (x) (hx : x ∈ X) :
      ∃ I ⊆ Hᶜ, I.card = 9 ∧ x ∉ I ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
    obtain ⟨h,hh,missx⟩ := miss x (sub hx)
    exact ⟨G.neighborFinset h,all_outside G H hi h hh,
      (card_neighborFinset_eq_degree G h).trans (nine h hh),
      fun k => missx ((G.mem_neighborFinset _ _).mp k),independent_neighbors G tf h⟩
  obtain ⟨g,inj,edge⟩ := matching_nine G Hᶜ X sub (independent_neighbors G tf a) avoid small
  let f (x : Fin 25) := if hx : x ∈ X then g ⟨x,hx⟩ else x
  have e (x) (hx : x ∈ X) : f x = g ⟨x,hx⟩ := dif_pos hx
  have fi : Set.InjOn f X := by
    intro x hx y hy k
    rw [e x hx,e y hy] at k
    exact congrArg Subtype.val (inj k)
  have pair (x) (hx : x ∈ X) : f x ∈ Hᶜ \ X ∧ G.Adj x (f x) := by
    rw [e x hx]
    exact edge ⟨x,hx⟩
  have onto : X.image f = Hᶜ \ X := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun x hx => (pair x hx).1
    · rw [card_image_of_injOn fi,card_sdiff_of_subset sub,card_compl,Fintype.card_fin,size,xc]
  refine ⟨X,sub,xc,f,fi,onto,fun x hx => (pair x hx).2,?_⟩
  intro x hx h hh
  have excl (y) (hy : y ∈ X) (yh : G.Adj h (f y)) : ¬ G.Adj h y := fun ky =>
    independent_neighbors G tf h y ((G.mem_neighborFinset _ _).mpr ky)
      (f y) ((G.mem_neighborFinset _ _).mpr yh) (pair y hy).2
  refine ⟨excl x hx,?_⟩
  let J := X ∩ G.neighborFinset h
  have cover : G.neighborFinset h ⊆ J ∪ (X \ J).image f := by
    intro w hw
    by_cases wx : w ∈ X
    · exact mem_union_left _ (mem_inter.mpr ⟨wx,hw⟩)
    have k : w ∈ X.image f := by
      rw [onto]
      exact mem_sdiff.mpr ⟨all_outside G H hi h hh hw,wx⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp k
    have ny := excl y hy ((G.mem_neighborFinset _ _).mp hw)
    exact mem_union_right _ (mem_image_of_mem f (mem_sdiff.mpr ⟨hy,fun z =>
      ny ((G.mem_neighborFinset _ _).mp (mem_inter.mp z).2)⟩))
  have sub' : J ⊆ X := inter_subset_left
  have eq : G.neighborFinset h = J ∪ (X \ J).image f := by
    apply eq_of_subset_of_card_le cover
    have t := card_union_le J ((X \ J).image f)
    have b := card_image_le (s := X \ J) (f := f)
    have c := card_le_card sub'
    rw [card_sdiff_of_subset sub'] at b
    rw [card_neighborFinset_eq_degree,nine h hh]
    omega
  intro no
  rw [← mem_neighborFinset,eq]
  exact mem_union_right _ (mem_image_of_mem f (mem_sdiff.mpr ⟨hx,fun z =>
    no ((G.mem_neighborFinset _ _).mp (mem_inter.mp z).2)⟩))

lemma majority_side (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (H : Finset (Fin 25)) (size : H.card = 7)
    (miss : ∀ x ∈ Hᶜ, ∃ h ∈ H, ¬ G.Adj h x)
    (X : Finset (Fin 25)) (sub : X ⊆ Hᶜ) (xc : X.card = 9)
    (f : Fin 25 → Fin 25) (fi : Set.InjOn f X) (onto : X.image f = Hᶜ \ X)
    (sides : ∀ x ∈ X, ∀ h ∈ H, G.Adj h (f x) ↔ ¬ G.Adj h x) :
    let s (x) := (G.neighborFinset x ∩ H).card
    let R := Hᶜ.filter fun x => 4 ≤ s x
    R.card = 9 ∧ (∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y) ∧
      (∀ x ∈ Hᶜ, 1 ≤ s x ∧ s x ≤ 6) := by
  let s (x) := (G.neighborFinset x ∩ H).card
  let R := Hᶜ.filter fun x => 4 ≤ s x
  have cap (x) (hx : x ∈ Hᶜ) : s x ≤ 6 := by
    obtain ⟨h,hh,nh⟩ := miss x hx
    have lt : G.neighborFinset x ∩ H ⊂ H :=
      ⟨inter_subset_right, fun k => nh ((G.mem_neighborFinset x h).mp (mem_inter.mp (k hh)).1).symm⟩
    have := card_lt_card lt
    unfold s
    omega
  have out (x) (hx : x ∈ X) : f x ∈ Hᶜ := by
    have e := mem_image_of_mem f hx
    rw [onto] at e
    exact (mem_sdiff.mp e).1
  have comp (x) (hx : x ∈ X) : s (f x) + s x = 7 := by
    have eq : G.neighborFinset (f x) ∩ H = H \ G.neighborFinset x := by
      ext h
      rw [mem_inter,mem_sdiff,mem_neighborFinset,mem_neighborFinset,
        G.adj_comm (f x) h,G.adj_comm x h]
      by_cases hh : h ∈ H
      · simp only [sides x hx h hh,hh,and_true,true_and]
      · simp [hh]
    unfold s
    rw [eq,inter_comm,card_sdiff_add_card_inter,size]
  have rsize : R.card = 9 := by
    let u (x) := if 4 ≤ s x then 1 else (0:ℕ)
    have one (x) (hx : x ∈ X) : u (f x) + u x = 1 := by
      have := comp x hx
      unfold u
      split_ifs <;> omega
    have ar := sum_sdiff sub (f := u)
    rw [← onto,sum_image fi,← sum_add_distrib,sum_congr rfl one,
      sum_const,smul_eq_mul,xc] at ar
    unfold R
    rw [card_filter]
    exact ar.symm.trans (by decide)
  change R.card = 9 ∧ (∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y) ∧ (∀ x ∈ Hᶜ, 1 ≤ s x ∧ s x ≤ 6)
  refine ⟨rsize,?_,?_⟩
  · intro x hx y hy adj
    have dis : Disjoint (G.neighborFinset x ∩ H) (G.neighborFinset y ∩ H) := by
      refine disjoint_left.mpr fun h hx' hy' => ?_
      exact independent_neighbors G tf x y ((G.mem_neighborFinset _ _).mpr adj)
        h (mem_inter.mp hx').1 ((G.mem_neighborFinset y h).mp (mem_inter.mp hy').1)
    have le := card_le_card (union_subset (show G.neighborFinset x ∩ H ⊆ H from inter_subset_right)
      (show G.neighborFinset y ∩ H ⊆ H from inter_subset_right))
    rw [card_union_of_disjoint dis,size] at le
    have a : 4 ≤ s x := (mem_filter.mp hx).2
    have b : 4 ≤ s y := (mem_filter.mp hy).2
    exact (by have g : s x + s y ≤ 7 := le; omega)
  · intro x hx
    refine ⟨?_,cap x hx⟩
    by_cases h : x ∈ X
    · have := cap (f x) (out x h)
      have := comp x h
      omega
    have e : x ∈ X.image f := by rw [onto]; exact mem_sdiff.mpr ⟨hx,h⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp e
    have := cap y (sub hy)
    have := comp y hy
    omega

lemma isolated_class (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (H : Finset (Fin 25)) (size : H.card = 7)
    (fixed : ∀ x ∈ Hᶜ, H ⊆ G.neighborFinset x → G.neighborFinset x = H)
    (small : ∀ I ⊆ Hᶜ, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 9)
    (x : Fin 25) (xc : x ∈ Hᶜ) (eq : G.neighborFinset x = H) :
    let K := Hᶜ.filter fun v => G.neighborFinset v = H
    let T := Hᶜ \ K
    1 ≤ K.card ∧ K.card ≤ 9 ∧ T.card + K.card = 18 ∧
      (∀ y ∈ T, 1 ≤ (G.neighborFinset y ∩ H).card ∧ (G.neighborFinset y ∩ H).card ≤ 6) ∧
      (∀ I ⊆ T, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card + K.card ≤ 9) := by
  let K := Hᶜ.filter fun v => G.neighborFinset v = H
  let T := Hᶜ \ K
  have kc : K ⊆ Hᶜ := filter_subset _ _
  have none (a) (ha : a ∈ K) (b) (hb : b ∈ Hᶜ) : ¬ G.Adj a b := by
    rw [← mem_neighborFinset,(mem_filter.mp ha).2]
    exact mem_compl.mp hb
  have xt : x ∈ K := mem_filter.mpr ⟨xc,eq⟩
  refine ⟨card_pos.mpr ⟨x,xt⟩,small K kc (fun a ha b hb => none a ha b (kc hb)),?_,?_,?_⟩
  · change (Hᶜ \ K).card + K.card = 18
    rw [card_sdiff_of_subset kc,card_compl,Fintype.card_fin,size]
    have := small K kc (fun a ha b hb => none a ha b (kc hb))
    omega
  · intro y hy
    obtain ⟨yc,ny⟩ := mem_sdiff.mp hy
    obtain ⟨z,xz,yz⟩ := sat x y (fun e => ny (e ▸ xt)) (none x xt y yc)
    have zh : z ∈ H := eq ▸ (G.mem_neighborFinset x z).mpr xz
    have d : G.neighborFinset y ∩ H ⊂ H := by
      refine ⟨inter_subset_right, fun k => ny (mem_filter.mpr ⟨yc,fixed y yc ?_⟩)⟩
      exact fun _ h => (mem_inter.mp (k h)).1
    exact ⟨card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr yz,zh⟩⟩,
      by have := card_lt_card d; omega⟩
  · intro I it ii
    have ic : I ⊆ Hᶜ := it.trans sdiff_subset
    have dj : Disjoint I K := disjoint_left.mpr fun _ h k => (mem_sdiff.mp (it h)).2 k
    rw [← card_union_of_disjoint dj]
    apply small _ (union_subset ic kc)
    intro a ha b hb
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact ii a ha b hb
    · exact fun h => none b hb a (ic ha) h.symm
    · exact none a ha b (ic hb)
    · exact none a ha b (kc hb)

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro ten core paired G inst tf sat bot top degree ind bad sep lim H size
  change H.card = 7 at size
  have nine (a) (ha : a ∈ H) : G.degree a = 9 := (mem_filter.mp ha).2
  have hi (x) (hx : x ∈ H) (y) (hy : y ∈ H) : ¬ G.Adj x y := by
    intro e
    have := sep x y e (nine x hx)
    have := nine y hy
    omega
  have cap (y) (hy : y ∈ Hᶜ) : G.degree y ≤ 8 := by
    have ne : G.degree y ≠ 9 := fun h => mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := (degree y).2
    omega
  have wt : (∑ x ∈ H, G.degree x) = 63 := by
    rw [sum_congr rfl nine,sum_const,smul_eq_mul,size]
  have bc : Hᶜ.card = 18 := by rw [card_compl,Fintype.card_fin,size]
  have small (I) (sub : I ⊆ Hᶜ) (ii : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
      I.card ≤ 9 := by
    by_contra! h
    have mx := (ind I ii).1
    have ic : I.card = 10 := by omega
    have xc : (Hᶜ \ I).card = 8 := by rw [card_sdiff_of_subset sub,bc,ic]
    have a := exterior_budget G tf bad H I hi ii sub (Or.inl xc) cap wt
    dsimp only at a
    rw [if_pos xc] at a
    have b := sum_le_sum (s := Hᶜ \ I) (fun x hx => cap x (mem_sdiff.mp hx).1)
    rw [sum_const,xc,smul_eq_mul] at b
    have d := sum_sdiff sub (f := fun x => G.degree x)
    have z := sum_add_sum_compl H (fun x => G.degree x)
    rw [sum_degrees_eq_twice_card_edges,wt] at z
    exact ten G tf sat bot top degree ind bad sep lim size I sub ii ic xc a.1 a.2.2 (by omega)
  have fixed := common_seven G tf sat top (fun y => (degree y).1) bad
    (fun y => (lim y).2) H hi size cap wt
  have miss (x) (xc : x ∈ Hᶜ) : ∃ h ∈ H, ¬ G.Adj h x := by
    by_contra! hh
    have eq := fixed x xc (fun h hH => (G.mem_neighborFinset x h).mpr (hh h hH).symm)
    obtain ⟨a,b,c,d,e⟩ := isolated_class G sat H size fixed small x xc eq
    exact core G tf sat bot top degree ind bad sep lim size a b c d e
  obtain ⟨Y,sub,yc,f,fi,onto,edge,sides⟩ := complementary_pairs G tf H hi size nine miss small
  obtain ⟨rc,ri,bounds⟩ := majority_side G tf H size miss Y sub yc f fi onto sides
  let R := Hᶜ.filter fun x => 4 ≤ (G.neighborFinset x ∩ H).card
  have rsub : R ⊆ Hᶜ := filter_subset _ _
  change R.card = 9 at rc
  have xc : (Hᶜ \ R).card = 9 := by rw [card_sdiff_of_subset rsub,bc,rc]
  have a := exterior_budget G tf bad H R hi ri rsub (Or.inr xc) cap wt
  dsimp only at a
  rw [if_neg (show (Hᶜ \ R).card ≠ 8 by omega),rc] at a
  have num (P Q : ℕ) (lower : 42 ≤ P+Q) (upper : Q+63 ≤ P+8*9) :
      17 ≤ P ∧ Q ≤ P+9 := by omega
  have res := num _ _ a.1 a.2.1
  exact paired G tf sat bot top degree ind bad sep lim size small Y sub yc f fi onto edge sides
    bounds rc xc ri a.1 res.1 res.2
end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2
