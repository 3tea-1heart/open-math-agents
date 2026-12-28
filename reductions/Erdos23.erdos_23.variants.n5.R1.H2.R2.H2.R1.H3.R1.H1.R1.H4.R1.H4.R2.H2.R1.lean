import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H4.R2.H2.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H4.R2.H2
-- Credit: @Aranduil

/-!
# Common neighbours of seven degree-nine vertices

For every vertex v, the residual neighbours of v form an independent set.
Move any profitable subset to the side of H. If v is in H, simultaneously
move v to the opposite side. Double counting the gains gives a bound on
the number of vertices whose neighbourhood is exactly H.

The unrestricted move inequality is imported from the earlier reduction
by @AvPrince26. This file only uses its applications to independent sets.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2_H2_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1

open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

/-- A permutation on 17 vertices with 1 missing edge per high vertex. -/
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
    let K := Hᶜ.filter fun v => G.neighborFinset v = H
    let T := Hᶜ \ K
    K.card = 1 → T.card = 17 →
    (∀ y ∈ T, 1 ≤ (G.neighborFinset y ∩ H).card ∧ (G.neighborFinset y ∩ H).card ≤ 6) →
    (∀ I ⊆ T, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card + K.card ≤ 9) →
    let s (x : Fin 25) := (G.neighborFinset x ∩ H).card
    (∑ x ∈ T, s x) = 56 →
    (∑ x ∈ T, G.degree x) + 70 = 2*G.edgeFinset.card →
    (∀ U ⊆ T, (∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) → ∀ A ⊆ H,
      89 + (∑ x ∈ U, (G.degree x + 2 * (G.neighborFinset x ∩ A).card - 2*s x)) ≤
        G.edgeFinset.card + 9*A.card) →
    2073 + (∑ x ∈ T, ((G.degree x - s x) * (G.degree x - 2*s x) +
        s x * (G.degree x + 2 - 2*s x))) ≤ 24 * G.edgeFinset.card →
    ∀ f : Fin 25 → Fin 25, Set.InjOn f T → T.image f = T →
    (∀ x ∈ T, G.Adj x (f x)) →
    (∀ h ∈ H, (G.neighborFinset h ∩ T).card = 8) →
    (∀ h ∈ H, (T.filter fun x => ¬ G.Adj h x ∧ ¬ G.Adj h (f x)).card = 1) →
    False

/-- A permutation on 16 vertices with 2 missing edges per high vertex. -/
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
    K.card = 2 → T.card = 16 →
    (∀ y ∈ T, 1 ≤ (G.neighborFinset y ∩ H).card ∧ (G.neighborFinset y ∩ H).card ≤ 6) →
    (∀ I ⊆ T, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card + K.card ≤ 9) →
    let s (x : Fin 25) := (G.neighborFinset x ∩ H).card
    (∑ x ∈ T, s x) = 49 →
    (∑ x ∈ T, G.degree x) + 77 = 2*G.edgeFinset.card →
    (∀ U ⊆ T, (∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) → ∀ A ⊆ H,
      89 + (∑ x ∈ U, (G.degree x + 2 * (G.neighborFinset x ∩ A).card - 2*s x)) ≤
        G.edgeFinset.card + 9*A.card) →
    1984 + (∑ x ∈ T, ((G.degree x - s x) * (G.degree x - 2*s x) +
        s x * (G.degree x + 2 - 2*s x))) ≤ 23 * G.edgeFinset.card →
    ∀ f : Fin 25 → Fin 25, Set.InjOn f T → T.image f = T →
    (∀ x ∈ T, G.Adj x (f x)) →
    (∀ h ∈ H, (G.neighborFinset h ∩ T).card = 7) →
    (∀ h ∈ H, (T.filter fun x => ¬ G.Adj h x ∧ ¬ G.Adj h (f x)).card = 2) →
    False

/-- Double-count a weight depending only on the second endpoint. -/
lemma sum_incidence (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (V T : Finset (Fin 25)) (f : Fin 25 → ℕ) :
    (∑ v ∈ V, ∑ x ∈ G.neighborFinset v ∩ T, f x) =
      ∑ x ∈ T, (G.neighborFinset x ∩ V).card * f x := by
  simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, sum_filter,
    mem_neighborFinset]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [G.adj_comm _ x, ← mem_neighborFinset]
  rw [← sum_filter, sum_const, smul_eq_mul]

/-- Moving a subset of U and simultaneously switching a subset of H.
    Only the vertices with a positive gain need to be moved. -/
lemma profit (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (wt : (∑ x ∈ H, G.degree x) = 63)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (U : Finset (Fin 25)) (sub : U ⊆ Hᶜ)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
    (A : Finset (Fin 25)) (ha : A ⊆ H) :
    89 + (∑ x ∈ U, (G.degree x + 2 * (G.neighborFinset x ∩ A).card -
      2 * (G.neighborFinset x ∩ H).card)) ≤ G.edgeFinset.card + ∑ x ∈ A, G.degree x := by
  let f (x) := G.degree x + 2 * (G.neighborFinset x ∩ A).card
  let g (x) := 2 * (G.neighborFinset x ∩ H).card
  let V := U.filter fun x => g x < f x
  have vu : V ⊆ U := filter_subset _ _
  have dis : Disjoint H V := disjoint_left.mpr fun _ h h' => mem_compl.mp (sub (vu h')) h
  have bound := move_bound G H hi bad A V ha dis
  have vi : ∀ x ∈ V, ∀ y ∈ V, ¬ G.Adj x y := fun x hx y hy => ui x (vu hx) y (vu hy)
  rw [wt, sum_add_distrib (s := V) (f := g), inside_zero G V vi, add_zero] at bound
  have eq : (∑ x ∈ U, (f x - g x)) + ∑ x ∈ V, g x = ∑ x ∈ V, f x := by
    have same : (∑ x ∈ U, (f x - g x)) = ∑ x ∈ V, (f x - g x) := by
      unfold V
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [same, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
  change 89 + (∑ x ∈ V, f x) ≤ G.edgeFinset.card + (∑ x ∈ A, G.degree x) + ∑ x ∈ V, g x at bound
  rw [← eq, ← add_assoc] at bound
  exact Nat.le_of_add_le_add_right bound

/-- Use v in T with no high flip and v in H with one high flip. -/
lemma sum_profit (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (H T : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (nine : ∀ v ∈ H, G.degree v = 9) (size : H.card = 7)
    (sub : T ⊆ Hᶜ)
    (split : ∀ x ∈ T, (G.neighborFinset x ∩ T).card + (G.neighborFinset x ∩ H).card = G.degree x)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) :
    let s (x : Fin 25) := (G.neighborFinset x ∩ H).card
    89 * T.card + 80 * 7 +
      (∑ x ∈ T, ((G.degree x - s x) * (G.degree x - 2*s x) +
        s x * (G.degree x + 2 - 2*s x))) ≤ (T.card + 7) * G.edgeFinset.card := by
  intro s
  have wt : (∑ x ∈ H, G.degree x) = 63 := by
    rw [sum_congr rfl nine, sum_const, smul_eq_mul, size]
  have ok (v : Fin 25) : ∀ x ∈ G.neighborFinset v ∩ T,
      ∀ y ∈ G.neighborFinset v ∩ T, ¬ G.Adj x y :=
    fun x hx y hy => independent_neighbors G tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  let f (x) := G.degree x - 2*s x
  let g (x) := G.degree x + 2 - 2*s x
  have low (v) (_ : v ∈ T) :
      89 + (∑ x ∈ G.neighborFinset v ∩ T, f x) ≤ G.edgeFinset.card := by
    have z := profit G H hi wt bad _ (inter_subset_right.trans sub) (ok v) ∅ (empty_subset _)
    simpa only [inter_empty,card_empty,mul_zero,add_zero,sum_empty] using z
  have high (v) (hv : v ∈ H) :
      80 + (∑ x ∈ G.neighborFinset v ∩ T, g x) ≤ G.edgeFinset.card := by
    have z := profit G H hi wt bad _ (inter_subset_right.trans sub) (ok v) {v} (singleton_subset_iff.mpr hv)
    have one (x) (hx : x ∈ G.neighborFinset v ∩ T) :
        (G.neighborFinset x ∩ {v}).card = 1 := by
      have e : v ∈ G.neighborFinset x := by
        exact (G.mem_neighborFinset x v).mpr ((G.mem_neighborFinset v x).mp (mem_inter.mp hx).1).symm
      rw [inter_eq_right.mpr (singleton_subset_iff.mpr e),card_singleton]
    have eq (x) (hx : x ∈ G.neighborFinset v ∩ T) :
        G.degree x + 2 * (G.neighborFinset x ∩ {v}).card -
          2 * (G.neighborFinset x ∩ H).card = g x := by rw [one x hx, mul_one]
    rw [sum_singleton, nine v hv, sum_congr rfl eq] at z
    change 80 + (G.neighborFinset v ∩ T).sum g ≤ G.edgeFinset.card
    omega
  have a := sum_le_sum low
  have b := sum_le_sum high
  simp only [sum_add_distrib, sum_const, smul_eq_mul, size, sum_incidence] at a b
  have eq (x) (hx : x ∈ T) : (G.neighborFinset x ∩ T).card * f x =
      (G.degree x - s x) * f x := by
    have z := split x hx
    unfold s
    rw [Nat.sub_eq_of_eq_add z.symm]
  rw [sum_congr rfl eq] at a
  rw [sum_add_distrib,add_mul]
  change 89*T.card + 80*7 + ((∑ x ∈ T, (G.degree x - s x) * f x) +
    ∑ x ∈ T, (G.neighborFinset x ∩ H).card * g x) ≤ _
  rw [Nat.mul_comm 89]
  omega

/-- Linear lower bound on each contribution. -/
lemma tangency (d s : ℕ) (pos : 1 ≤ s) (cap : d ≤ 8) (le : s ≤ d) :
    13*d ≤ (d-s)*(d-2*s) + s*(d+2-2*s) + 14*s + 40 := by
  have e : d-2*s + 2*s ≥ d := by omega
  have h : d+2-2*s + 2*s ≥ d+2 := by omega
  have k := Nat.mul_le_mul_left (d-s) e
  have l := Nat.mul_le_mul_left s h
  have q : 13*d + 2*s*d ≤ d*d + 16*s + 40 := by
    by_cases a : d = 8
    · subst d; omega
    · have lo : d ≤ 5 + 2*s := by omega
      nlinarith [Nat.mul_le_mul_left (8-d) lo, Nat.sub_add_cancel cap]
  nlinarith [Nat.sub_add_cancel le]

lemma common_cap (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H T : Finset (Fin 25)) (k : ℕ) (size : T.card + k = 18)
    (lo : 97 ≤ G.edgeFinset.card)
    (sumD : (∑ x ∈ T, G.degree x) + 63 + 7*k = 2*G.edgeFinset.card) :
    let s (x : Fin 25) := (G.neighborFinset x ∩ H).card
    (∑ x ∈ T, s x) + 7*k = 63 →
    (∀ x ∈ T, 1 ≤ s x ∧ G.degree x ≤ 8) →
    89 * T.card + 80 * 7 +
      (∑ x ∈ T, ((G.degree x - s x) * (G.degree x - 2*s x) +
        s x * (G.degree x + 2 - 2*s x))) ≤ (T.card + 7) * G.edgeFinset.card →
    k ≤ 2 := by
  intro s sumS localBound upper
  have lower := sum_le_sum (s := T) (fun x hx =>
    tangency (G.degree x) (s x) (localBound x hx).1 (localBound x hx).2
      ((card_le_card (show G.neighborFinset x ∩ H ⊆ G.neighborFinset x from inter_subset_left)).trans_eq
        (G.card_neighborFinset_eq_degree x)))
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at lower upper
  by_contra! h
  have a : T.card ≤ 15 := by omega
  nlinarith [Nat.mul_le_mul (show T.card + 7 ≤ 22 by omega) lo]

lemma totals (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H K : Finset (Fin 25)) (size : H.card = 7)
    (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (nine : ∀ v ∈ H, G.degree v = 9)
    (sub : K ⊆ Hᶜ) (ks : ∀ v ∈ K, G.neighborFinset v = H) :
    let T := Hᶜ \ K
    ((∑ x ∈ T, G.degree x) + 63 + 7*K.card = 2*G.edgeFinset.card) ∧
    ((∑ x ∈ T, (G.neighborFinset x ∩ H).card) + 7*K.card = 63) ∧
    (∀ x ∈ T, (G.neighborFinset x ∩ T).card + (G.neighborFinset x ∩ H).card = G.degree x) ∧
    (∀ h ∈ H, (G.neighborFinset h ∩ T).card + K.card = 9) := by
  intro T
  have wt : (∑ x ∈ H, G.degree x) = 63 := by
    rw [sum_congr rfl nine, sum_const, smul_eq_mul, size]
  have atK (x) (hx : x ∈ K) : G.degree x = 7 := by
    rw [← G.card_neighborFinset_eq_degree x, ks x hx, size]
  have toK (x) (hx : x ∈ K) : (G.neighborFinset x ∩ H).card = 7 := by
    rw [ks x hx, inter_self, size]
  have ext (x) (hx : x ∈ H) : (G.neighborFinset x ∩ Hᶜ).card = G.degree x := by
    rw [inter_eq_left.mpr (all_outside G H hi x hx), G.card_neighborFinset_eq_degree]
  refine ⟨?_,?_,?_,?_⟩
  · have eq := sum_add_sum_compl H (fun x => G.degree x)
    rw [sum_degrees_eq_twice_card_edges, wt, ← sum_sdiff sub, sum_congr rfl atK,
      sum_const, smul_eq_mul] at eq
    unfold T
    omega
  · have eq := sum_flip G Hᶜ H
    rw [sum_congr rfl ext, wt, ← sum_sdiff sub, sum_congr rfl toK, sum_const,
      smul_eq_mul] at eq
    unfold T
    omega
  · intro x hx
    have empty : G.neighborFinset x ∩ K = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      have e := (G.mem_neighborFinset y x).mpr
        ((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).symm
      rw [ks y (mem_inter.mp hy).2] at e
      exact mem_compl.mp (mem_sdiff.mp hx).1 e
    have eq := decompose G Hᶜ K sub x
    rw [empty,card_empty,zero_add] at eq
    have t := decompose G univ H (subset_univ _) x
    rw [inter_univ,G.card_neighborFinset_eq_degree] at t
    rw [eq,add_comm]
    exact t
  · intro h hh
    have kh : K ⊆ G.neighborFinset h := by
      intro x hx
      rw [mem_neighborFinset, adj_comm, ← mem_neighborFinset, ks x hx]
      exact hh
    have eq := decompose G Hᶜ K sub h
    rw [inter_eq_right.mpr kh, ext h hh, nine h hh] at eq
    rwa [add_comm]

/-- In the bipartite double cover of T, a deficient set J would
    give a deficient independent set by removing J's neighbours. -/
lemma permutation (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (H K : Finset (Fin 25)) (size : H.card = 7)
    (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (nine : ∀ v ∈ H, G.degree v = 9)
    (ks : ∀ v ∈ K, G.neighborFinset v = H) :
    let T := Hᶜ \ K
    (∀ x ∈ T, (G.neighborFinset x ∩ H).card ≤ 6) →
    (∀ I ⊆ T, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card + K.card ≤ 9) →
    ∃ f : Fin 25 → Fin 25, Set.InjOn f T ∧ T.image f = T ∧ ∀ x ∈ T, G.Adj x (f x) := by
  intro T lim small
  have cap (I) (sub : I ⊆ Hᶜ) (ii : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) : I.card ≤ 9 := by
    have low := small (I \ K) (sdiff_subset_sdiff sub (Subset.refl _))
      (fun a ha b hb => ii _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hb).1)
    have z := card_sdiff_add_card_inter I K
    have le : (I ∩ K).card ≤ K.card := card_le_card inter_subset_right
    omega
  have avoid (x) (hx : x ∈ T) :
      ∃ I ⊆ Hᶜ, I.card = 9 ∧ x ∉ I ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
    have miss : ∃ h ∈ H, ¬ G.Adj h x := by
      by_contra! h
      have inc : H ⊆ G.neighborFinset x := fun v hv =>
        (G.mem_neighborFinset _ _).mpr (h v hv).symm
      have bound := lim x hx
      rw [inter_eq_right.mpr inc, size] at bound
      omega
    obtain ⟨h,hh,missx⟩ := miss
    exact ⟨G.neighborFinset h,all_outside G H hi h hh,
      (card_neighborFinset_eq_degree G h).trans (nine h hh),
      fun z => missx ((G.mem_neighborFinset _ _).mp z),independent_neighbors G tf h⟩
  let R (x : Fin 25) := G.neighborFinset x ∩ T
  have hall (J) (sub : J ⊆ T) : J.card ≤ (J.biUnion R).card := by
    let N := J.biUnion R
    let U := J \ N
    have uj : U ⊆ J := sdiff_subset
    have none (a) (ha : a ∈ U) (b) (hb : b ∈ J) : ¬ G.Adj a b := by
      intro e
      exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr
        ⟨b,hb,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm, sub (uj ha)⟩⟩)
    obtain ⟨g,inj,edge⟩ := matching_nine G Hᶜ U ((uj.trans sub).trans sdiff_subset)
      (fun a ha b hb => none a ha b (uj hb)) (fun a ha => avoid a (sub (uj ha))) cap
    have cover : univ.image g ⊆ N \ J := by
      intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      obtain ⟨mem,e⟩ := edge a
      have good : g a ∉ K := by
        intro bad
        have h := (G.mem_neighborFinset _ _).mpr e.symm
        rw [ks _ bad] at h
        exact mem_compl.mp (mem_sdiff.mp (sub (uj a.property))).1 h
      have gt : g a ∈ T := mem_sdiff.mpr ⟨(mem_sdiff.mp mem).1,good⟩
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,uj a.property,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,gt⟩⟩,fun h => none a a.property _ h e⟩
    have le := card_le_card cover
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe] at le
    have j := card_sdiff_add_card_inter J N
    have n := card_sdiff_add_card_inter N J
    rw [inter_comm N J] at n
    change N.card ≥ J.card
    unfold U at le
    omega
  have hm (S : Finset T) : S.card ≤ (S.biUnion (fun x : T => R x.val)).card := by
    have ss : S.image Subtype.val ⊆ T := by
      intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact v.property
    have he := hall _ ss
    rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at he
    exact he
  obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_exists_injective
    (fun x : T => R x.val)).mp hm
  let f (x : Fin 25) := if hx : x ∈ T then g ⟨x,hx⟩ else x
  have e (x) (hx : x ∈ T) : f x = g ⟨x,hx⟩ := dif_pos hx
  have fi : Set.InjOn f T := by
    intro x hx y hy k
    rw [e x hx,e y hy] at k
    exact congrArg Subtype.val (inj k)
  have pair (x) (hx : x ∈ T) : f x ∈ T ∧ G.Adj x (f x) := by
    rw [e x hx]
    have m := mem_inter.mp (ok ⟨x,hx⟩)
    exact ⟨m.2,(G.mem_neighborFinset _ _).mp m.1⟩
  refine ⟨f,fi,?_,fun x hx => (pair x hx).2⟩
  exact eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx => (pair x hx).1)
    (card_image_of_injOn fi).ge

/-- Each h misses both endpoints on exactly k directed edges. -/
lemma holes (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (T : Finset (Fin 25)) (k : ℕ) (size : T.card + k = 18)
    (f : Fin 25 → Fin 25) (fi : Set.InjOn f T) (onto : T.image f = T)
    (edge : ∀ x ∈ T, G.Adj x (f x))
    (h : Fin 25) (count : (G.neighborFinset h ∩ T).card + k = 9) :
    (T.filter fun x => ¬ G.Adj h x ∧ ¬ G.Adj h (f x)).card = k := by
  let U := G.neighborFinset h ∩ T
  let V := T.filter fun x => G.Adj h (f x)
  have eq : V.image f = U := by
    unfold V U
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2,
        (image_subset_iff.mp onto.subset) x (mem_filter.mp hx).1⟩
    · intro hy
      have m := (mem_inter.mp hy).2
      rw [← onto] at m
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,(G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1⟩,rfl⟩
  have cards : V.card = U.card := by
    rw [← eq,card_image_of_injOn (fi.mono (show (V : Set (Fin 25)) ⊆ T from filter_subset _ _))]
  have sep : Disjoint U V := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact independent_neighbors G tf h _ (mem_inter.mp hx).1 _
      ((G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2) (edge x (mem_inter.mp hx).2)
  have sub : U ∪ V ⊆ T := union_subset inter_subset_right (filter_subset _ _)
  have rest : (T.filter fun x => ¬ G.Adj h x ∧ ¬ G.Adj h (f x)) = T \ (U ∪ V) := by
    ext x
    by_cases hx : x ∈ T <;> simp [hx,U,V]
  rw [rest,card_sdiff_of_subset sub,card_union_of_disjoint sep]
  change U.card + k = 9 at count
  omega
theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2.H2 := by
  intro one two G inst tf sat bot top degree ind bad sep lim H size K T low _ height labels small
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
  have sub : K ⊆ Hᶜ := filter_subset _ _
  have ks (v) (hv : v ∈ K) : G.neighborFinset v = H := (mem_filter.mp hv).2
  have ts : T ⊆ Hᶜ := sdiff_subset
  obtain ⟨ds,ss,split,each⟩ := totals G H K size hi nine sub ks
  have upper := sum_profit G tf H T hi nine size ts split bad
  have bound := common_cap G H T K.card height bot ds ss
    (fun x hx => ⟨(labels x hx).1,cap x (ts hx)⟩) upper
  obtain ⟨f,fi,onto,edge⟩ := permutation G tf H K size hi nine ks
    (fun x hx => (labels x hx).2) small
  have missing (h) (hh : h ∈ H) := holes G tf T K.card height f fi onto edge h (each h hh)
  have every (U) (us : U ⊆ T) (ui : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b)
      (A) (asub : A ⊆ H) :
      89 + (∑ x ∈ U, (G.degree x + 2 * (G.neighborFinset x ∩ A).card -
        2 * (G.neighborFinset x ∩ H).card)) ≤ G.edgeFinset.card + 9*A.card := by
    have le := profit G H hi wt bad U (us.trans ts) ui A asub
    rwa [sum_congr rfl (fun x hx => nine x (asub hx)), sum_const, smul_eq_mul, Nat.mul_comm A.card] at le
  dsimp only at upper
  change (∑ x ∈ T, G.degree x) + 63 + 7*K.card = 2*G.edgeFinset.card at ds
  change (∑ x ∈ T, (G.neighborFinset x ∩ H).card) + 7*K.card = 63 at ss
  change ∀ h ∈ H, (G.neighborFinset h ∩ T).card + K.card = 9 at each
  have alt : K.card = 1 ∨ K.card = 2 := by omega
  rcases alt with a|a
  · have nt : T.card = 17 := by omega
    rw [nt] at upper
    rw [a] at missing
    exact one G tf sat bot top degree ind bad sep lim size a nt labels small
      (show (∑ x ∈ T, (G.neighborFinset x ∩ H).card) = 56 by omega)
      (show (∑ x ∈ T, G.degree x) + 70 = 2*G.edgeFinset.card by omega) every upper f fi onto edge
      (fun h hh => Nat.add_right_cancel ((each h hh).trans (by rw [a]))) missing
  · have nt : T.card = 16 := by omega
    rw [nt] at upper
    rw [a] at missing
    exact two G tf sat bot top degree ind bad sep lim size a nt labels small
      (show (∑ x ∈ T, (G.neighborFinset x ∩ H).card) = 49 by omega)
      (show (∑ x ∈ T, G.degree x) + 77 = 2*G.edgeFinset.card by omega) every upper f fi onto edge
      (fun h hh => Nat.add_right_cancel ((each h hh).trans (by rw [a]))) missing

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2_H2_R1
