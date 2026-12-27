import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H4.R2.H3.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H4.R2.H3
-- Credit: @czm111111

/-
# A seven by nine incidence problem

Orient the complementary matching by support size. Record only the
smaller endpoint's neighbours in H. The two degree deficits on each
pair sum to a global budget. A two-colouring of the nine smaller
endpoints raises the incidence lower bound from 42 to 46. A neighbour
of the larger endpoint has a label contained in its partner's label.

For each high vertex, two different cuts of the graph yield constraints
on the nine labels. Combine the degree sum on one row with a shift on
another row, cancelling the degrees and total edge count. The resulting
inequalities involve only inclusions and agreements between rows. The two
cases distinguish families with and without singleton labels.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2_H3_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2
/-
These are purely finite set inequalities, without free degree parameters.
The nine columns may repeat and are unordered. The seven rows can be
permuted freely. For enumeration, group equal columns and process groups
in order of increasing size of label, with a fixed tie break by multiplicity.
Once a group is placed, its sublabel count is final. The upper bound
1 + 2|A i| on each remaining column gives early pruning.
-/


/-- At least one singleton label. -/
def H1 : Prop :=
  ∀ A : Fin 9 → Finset (Fin 7),
    (∃ i, (A i).card = 1) →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    46 ≤ (∑ i, ((A i).card +
      min (1 + (A i).card) (univ.filter fun j => A j ⊆ A i).card)) →
    (∀ a : Fin 7,
      let p := ∑ b : Fin 7, (9 - 2 * (univ.filter fun i => a ∈ A i ↔ b ∈ A i).card)
      p ≤ 12 ∧ ∀ g : Fin 7,
        p + (∑ i, if g ∈ A i then (if a ∈ A i then 0 else 10 - 2 * (A i).card)
          else (if a ∈ A i then 10 - 2 * (7 - (A i).card) else 0)) ≤ 29) →
    False

/-- All labels are pairs or triples. -/
def H2 : Prop :=
  ∀ A : Fin 9 → Finset (Fin 7),
    (∀ i, 2 ≤ (A i).card ∧ (A i).card ≤ 3) →
    46 ≤ (∑ i, ((A i).card +
      min (1 + (A i).card) (univ.filter fun j => A j ⊆ A i).card)) →
    (∀ a : Fin 7,
      let p := ∑ b : Fin 7, (9 - 2 * (univ.filter fun i => a ∈ A i ↔ b ∈ A i).card)
      p ≤ 12 ∧ ∀ g : Fin 7,
        p + (∑ i, if g ∈ A i then (if a ∈ A i then 0 else 10 - 2 * (A i).card)
          else (if a ∈ A i then 10 - 2 * (7 - (A i).card) else 0)) ≤ 29) →
    False


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/proofs/opg-odd-cycle-transversal-in-triangle-free-graphs.R1.H2.R1.H2.R1.H1.lean#L212-L256 (via LTS Wiki)
-- Adapted from my ten-vertex bipartization lemma. Use local predicates so the
-- only public definitions in this reduction are the two new hypotheses.
set_option maxHeartbeats 1800000 in
lemma cut_three {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (T : Finset V) (size : T.card = 9) :
    ∃ (c : V → Bool) (D : Finset (Sym2 V)), D.card ≤ 3 ∧
      ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c x = c y → s(x, y) ∈ D := by
  let Cut (U : Finset V) (k : ℕ) : Prop :=
    ∃ (c : V → Bool) (D : Finset (Sym2 V)), D.card ≤ k ∧
      ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c x = c y → s(x, y) ∈ D
  let N (U : Finset V) (x : V) := U.filter (G.Adj x)
  have cut_mono {U : Finset V} {k l : ℕ} (h : Cut U k) (hkl : k ≤ l) :
      Cut U l := by
    obtain ⟨c, D, hd, hp⟩ := h
    exact ⟨c, D, hd.trans hkl, hp⟩
  have extend_cut {U : Finset V} (x : V) (hx : x ∉ U) {k r : ℕ}
      (h : Cut U k) (hd : (N U x).card ≤ 2 * r + 1) :
      Cut (insert x U) (k + r) := by
    obtain ⟨c, D, hD, hc⟩ := h
    let A := N U x
    obtain ⟨b, hb⟩ : ∃ b : Bool, (A.filter (fun y => c y = b)).card ≤ r := by
      have ht := card_filter_add_card_filter_not (s := A) (fun y => c y = true)
      have he : A.filter (fun y => ¬ c y = true) = A.filter (fun y => c y = false) := by
        ext y
        simp
      rw [he] at ht
      change A.card ≤ 2 * r + 1 at hd
      by_cases h' : (A.filter fun y => c y = true).card ≤ r
      · exact ⟨true, h'⟩
      · exact ⟨false, by omega⟩
    let T := (A.filter (fun y => c y = b)).image (fun y => s(x, y))
    refine ⟨fun y => if y = x then b else c y, D ∪ T,
      (card_union_le _ _).trans (Nat.add_le_add hD (card_image_le.trans hb)), ?_⟩
    have fresh : ∀ y ∈ U, y ≠ x := by
      rintro y hy rfl
      exact hx hy
    have hnew (y : V) (hy : y ∈ U) (ha : G.Adj x y) (he : c y = b) : s(x, y) ∈ D ∪ T :=
      mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hy, ha⟩, he⟩, rfl⟩)
    intro u hu0 w hw0 hcheck heq
    rcases mem_insert.mp hu0 with rfl | hu <;> rcases mem_insert.mp hw0 with rfl | hw
    · exact (hcheck.ne rfl).elim
    · apply hnew w hw hcheck
      simpa [fresh w hw] using heq.symm
    · rw [Sym2.eq_swap]
      apply hnew u hu hcheck.symm
      simpa [fresh u hu] using heq
    · exact mem_union_left _ (hc u hu w hw hcheck (by simpa [fresh u hu, fresh w hw] using heq))
  have nbr_mono {S U : Finset V} (h : S ⊆ U) (x : V) : N S x ⊆ N U x :=
    filter_subset_filter _ h
  have grow {S U : Finset V} {k r : ℕ} (hs : S ⊆ U) (h : Cut S k)
      (hd : ∀ x ∈ U, x ∉ S → (N U x).card ≤ 2 * r + 1) :
      Cut U (k + (U.card - S.card) * r) := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_cases he : U ⊆ S
      · exact cut_mono (show Cut U k from (Subset.antisymm he hs) ▸ h)
          (Nat.le_add_right _ _)
      obtain ⟨x, hx, hxs⟩ := Finset.not_subset.mp he
      have hs' : S ⊆ U.erase x := subset_erase.mpr ⟨hs, hxs⟩
      have he' := ih _ (erase_ssubset hx) hs' fun y hy hy' =>
        (card_le_card (nbr_mono (erase_subset x U) y)).trans (hd y (mem_of_mem_erase hy) hy')
      have ht := extend_cut x (notMem_erase _ _) he' (r := r)
        ((card_le_card (nbr_mono (erase_subset x U) x)).trans (hd x hx hxs))
      have hm : U.card - S.card = (U.erase x).card - S.card + 1 := by
        have := card_le_card hs'
        have := card_erase_add_one hx
        omega
      rw [insert_erase hx] at ht
      rw [hm, Nat.add_mul, one_mul, ← add_assoc]
      exact ht
  have indep (ht : G.CliqueFree 3) {U : Finset V} {x a b : V}
      (ha : a ∈ N U x) (hb : b ∈ N U x) (he : G.Adj a b) : False :=
    G.isIndepSet_neighborSet_of_triangleFree ht x (mem_filter.mp ha).2 (mem_filter.mp hb).2 he.ne he
  have edge_cover (ht : G.CliqueFree 3) (U : Finset V) {x y : V} (hxy : G.Adj x y)
      {r : ℕ} (hd : ∀ z ∈ U, (N U z).card ≤ 2 * r + 1) :
      Cut U ((U.card - ((N U x).card + (N U y).card)) * r) := by
    let A := N U x
    let B := N U y
    have hdis : Disjoint A B := by
      refine disjoint_left.mpr ?_
      intro z hz hz'
      exact G.isIndepSet_neighborSet_of_triangleFree ht z (mem_filter.mp hz).2.symm
        (mem_filter.mp hz').2.symm hxy.ne hxy
    have hcut : Cut (A ∪ B) 0 := by
      refine ⟨fun z => decide (z ∈ A), ∅, le_rfl, ?_⟩
      intro a ha b hb he hc
      by_cases hm : a ∈ A
      · have hm' : b ∈ A := by simpa [hm] using hc.symm
        exact (indep ht hm hm' he).elim
      · have hm' : b ∉ A := by simpa [hm] using hc.symm
        exact (indep ht ((mem_union.mp ha).resolve_left hm)
          ((mem_union.mp hb).resolve_left hm') he).elim
    have hsub : A ∪ B ⊆ U := union_subset (filter_subset _ U) (filter_subset _ U)
    have he := grow hsub hcut (r := r) fun z hz _ => hd z hz
    rw [zero_add, card_union_of_disjoint hdis] at he
    exact he
  have two_pairs (T : Finset V) (ht : T.card ≤ 2) :
      ∃ D : Finset (Sym2 V), D.card ≤ 1 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → s(a, b) ∈ D := by
    by_cases h : ∃ x ∈ T, ∃ y ∈ T, x ≠ y
    · obtain ⟨x, hx, y, hy, hn⟩ := h
      have he : ({x,y} : Finset V) = T :=
        eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) (by simpa [hn] using ht)
      refine ⟨{s(x,y)}, by simp, ?_⟩
      rw [← he]
      intro a ha b hb hab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact mem_singleton_self _
      · exact mem_singleton.mpr Sym2.eq_swap
      · exact (hab rfl).elim
    · exact ⟨∅, by simp, fun a ha b hb hn => (h ⟨a, ha, b, hb, hn⟩).elim⟩
  have large_star (ht : G.CliqueFree 3) {U : Finset V} {x : V} (hx : x ∈ U)
      (hd : U.card ≤ (N U x).card + 3) : Cut U 1 := by
    let A := N U x
    let T := (U \ A).erase x
    have hm : x ∈ U \ A := by simp [A, N, hx]
    have hT : T.card ≤ 2 := by
      have hc := card_erase_add_one hm
      rw [card_sdiff_of_subset (show A ⊆ U from filter_subset _ _)] at hc
      change U.card ≤ A.card + 3 at hd
      change ((U \ A).erase x).card ≤ 2
      omega
    obtain ⟨D, hD, hdel⟩ := two_pairs T hT
    refine ⟨fun z => decide (z ∈ A), D, hD, ?_⟩
    intro a ha b hb he hc
    by_cases hma : a ∈ A
    · have hmb : b ∈ A := by simpa [hma] using hc.symm
      exact (indep ht hma hmb he).elim
    · have hmb : b ∉ A := by simpa [hma] using hc.symm
      have hax : a ≠ x := fun e => hmb (mem_filter.mpr ⟨hb, e ▸ he⟩)
      have hbx : b ≠ x := fun e => hma (mem_filter.mpr ⟨ha, e ▸ he.symm⟩)
      exact hdel a (mem_erase.mpr ⟨hax, mem_sdiff.mpr ⟨ha,hma⟩⟩)
        b (mem_erase.mpr ⟨hbx, mem_sdiff.mpr ⟨hb,hmb⟩⟩) he.ne
  let cost (n : ℕ) : ℕ := if n ≤ 4 then 0 else if n ≤ 7 then 1 else n - 6
  have peel_star {U : Finset V} {x : V} (hx : x ∈ U) (hU : U.card ≤ 7)
      (hlo : 2 ≤ (N U x).card) (hhi : (N U x).card ≤ 3)
      (hl : ∀ y ∈ N U x, (N U y).card ≤ 2)
      (ih : ∀ S ⊂ U, S.card ≤ 10 → Cut S (cost S.card)) :
      Cut U 1 := by
    let W := U.erase x
    let S := W \ N U x
    have hs : S ⊆ W := sdiff_subset
    have hsub : N U x ⊆ W := by
      exact subset_erase.mpr ⟨filter_subset _ _, by simp [N]⟩
    have hw : W.card + 1 = U.card := card_erase_add_one hx
    have hsc : S.card ≤ 4 := by
      change (W \ N U x).card ≤ 4
      rw [card_sdiff_of_subset hsub]
      omega
    have hbase := ih S (Finset.ssubset_of_subset_of_ssubset hs (erase_ssubset hx)) (by omega)
    have hrest : Cut W 0 := by
      have hn : ∀ y ∈ W, y ∉ S → (N W y).card ≤ 2 * 0 + 1 := by
        intro y hy hys
        have hym : y ∈ N U x := by
          by_contra hy'
          exact hys (mem_sdiff.mpr ⟨hy, hy'⟩)
        have hxy : x ∈ N U y := mem_filter.mpr ⟨hx,(mem_filter.mp hym).2.symm⟩
        have hcard := card_erase_add_one hxy
        have ht := hl y hym
        rw [show N W y = (N U y).erase x from filter_erase _ _ _]
        omega
      simpa [cost, hsc] using grow hs hbase hn
    have hi := extend_cut x (notMem_erase x U) hrest (r := 1)
      ((card_le_card (nbr_mono (erase_subset x U) x)).trans hhi)
    simpa [W, insert_erase hx] using hi
  have peel_one {U : Finset V} {x : V} (hx : x ∈ U) (hU : U.card ≤ 10)
      (hd : (N U x).card ≤ 1 ∨ (8 ≤ U.card ∧ (N U x).card ≤ 3))
      (ih : ∀ S ⊂ U, S.card ≤ 10 → Cut S (cost S.card)) :
      Cut U (cost U.card) := by
    have hs := card_erase_add_one hx
    have h := ih _ (erase_ssubset hx) (by omega)
    have hh := extend_cut x (notMem_erase x U) h (r := cost U.card - cost (U.erase x).card)
      ((card_le_card (nbr_mono (erase_subset x U) x)).trans (by
        unfold cost
        split_ifs <;> omega))
    rw [insert_erase hx] at hh
    exact cut_mono hh (by unfold cost; split_ifs <;> omega)
  have cut_ten (ht : G.CliqueFree 3) (U : Finset V) (hU : U.card ≤ 10) :
      Cut U (cost U.card) := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      rcases U.eq_empty_or_nonempty with hu | hu
      · subst U
        exact ⟨fun _ => false, ∅, Nat.zero_le _, by simp⟩
      by_cases hlow : ∃ x ∈ U, (N U x).card ≤ 1 ∨ (8 ≤ U.card ∧ (N U x).card ≤ 3)
      · obtain ⟨x, hx, hd⟩ := hlow
        exact peel_one hx hU hd ih
      push Not at hlow
      obtain ⟨x, hx, hmax⟩ := exists_max_image U (fun v => (N U v).card) hu
      have hmin (v : V) (hv : v ∈ U) : 2 ≤ (N U v).card := (hlow v hv).1
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (N U x).card from lt_of_lt_of_le (by decide : 0 < 2) (hmin x hx))
      obtain ⟨hyU, hxy⟩ := mem_filter.mp hy
      have whole (hc : U.card ≤ (N U x).card + (N U y).card) : Cut U (cost U.card) := by
        have he := edge_cover ht U hxy (r := U.card) fun z _ =>
          (show (N U z).card ≤ U.card from card_filter_le _ _).trans (by omega)
        rw [Nat.sub_eq_zero_of_le hc, zero_mul] at he
        exact cut_mono he (Nat.zero_le _)
      have hxmin := hmin x hx
      have hymin := hmin y hyU
      by_cases htiny : U.card ≤ 4
      · exact whole (by omega)
      by_cases hsmall : U.card ≤ 7
      · simp only [cost, if_neg htiny, if_pos hsmall]
        by_cases hbig : 4 ≤ (N U x).card
        · exact large_star ht hx (by omega)
        by_cases hp : ∃ w ∈ N U x, 3 ≤ (N U w).card
        · obtain ⟨w, hw, hw3⟩ := hp
          have hx3 : 3 ≤ (N U x).card := hw3.trans (hmax w (mem_filter.mp hw).1)
          have he := edge_cover ht U (mem_filter.mp hw).2 (r := 1) fun z hz =>
            (hmax z hz).trans (by omega)
          exact cut_mono he (by omega)
        · exact peel_star hx hsmall hxmin (by omega) (fun z hz =>
            Nat.le_of_not_gt fun h => hp ⟨z,hz,h⟩) ih
      have h4 (z : V) (hz : z ∈ U) : 4 ≤ (N U z).card := by
        have hh := (hlow z hz).2
        omega
      have hx4 := h4 x hx
      have hy4 := h4 y hyU
      by_cases hd : (N U x).card ≤ 5
      · have he := edge_cover ht U hxy (r := 2) fun z hz => (hmax z hz).trans hd
        exact cut_mono he (by simp only [cost, if_neg htiny, if_neg hsmall]; omega)
      · exact whole (by omega)
  have m := cut_ten tri T (by omega)
  simpa only [Cut, cost, size, show ¬ (9 ≤ 4) by decide, show ¬ (9 ≤ 7) by decide,
    ↓reduceIte, show 9 - 6 = 3 by decide] using m


lemma nine_loss (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (X : Finset (Fin 25)) (size : X.card = 9) :
    ∃ S ⊆ X, (∑ x ∈ S, (G.neighborFinset x ∩ S).card) +
      (∑ x ∈ X \ S, (G.neighborFinset x ∩ (X \ S)).card) ≤ 6 := by
  obtain ⟨c,D,dc,hc⟩ := cut_three G tf X size
  let S := X.filter fun x => c x = true
  have ss : S ⊆ X := filter_subset _ _
  let A := fun x => (G.neighborFinset x ∩ X).filter (fun y => c x = c y)
  let M := X.sigma (fun x => A x)
  have bd : M.card ≤ (D ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn (fun z => (s(z.1,z.2),decide (z.1 < z.2))) ?_ ?_
    · rintro ⟨x,y⟩ hz
      obtain ⟨hx,hy⟩ := mem_sigma.mp hz
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      obtain ⟨a,b⟩ := mem_inter.mp hy
      exact mem_product.mpr ⟨hc x hx y b ((G.mem_neighborFinset _ _).mp a) e,mem_univ _⟩
    · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu h
      change (s(x,y), decide (x < y)) = (s(u,v), decide (u < v)) at h
      obtain ⟨e,k⟩ := Prod.mk.inj h
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · by_cases lt : x < y
        · have : y < x := of_decide_eq_true (k.symm.trans (decide_eq_true lt))
          omega
        · by_cases gt : y < x
          · have : x < y := of_decide_eq_true (k.trans (decide_eq_true gt))
            omega
          · have : x = y := by omega
            subst y
            rfl
  have eq1 (x) (hx : x ∈ S) : G.neighborFinset x ∩ S = A x := by
    ext y
    have tx : c x = true := (mem_filter.mp hx).2
    simp [A,S,tx,and_assoc]
  have eq2 (x) (hx : x ∈ X \ S) : G.neighborFinset x ∩ (X \ S) = A x := by
    ext y
    have tx : c x ≠ true := fun k => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,k⟩)
    have fx : c x = false := by simpa using tx
    cases ey : c y <;> simp [A,S,fx,ey]
  refine ⟨S,ss,?_⟩
  change (X.sigma (fun x => A x)).card ≤ _ at bd
  rw [card_sigma,card_product,card_univ,Fintype.card_bool] at bd
  rw [sum_congr rfl (fun x hx => congrArg card (eq1 x hx)),
      sum_congr rfl (fun x hx => congrArg card (eq2 x hx)),add_comm,sum_sdiff ss]
  omega


/-- Place H and R on opposite sides. Test both orientations of the
colouring of X. Together they lose at most P + Q + 6 edges. -/
lemma cross_budget (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (H R : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (sub : R ⊆ Hᶜ) (size : (Hᶜ \ R).card = 9)
    (wt : (∑ x ∈ H, G.degree x) = 63) :
    46 + 63 ≤ (∑ x ∈ R, G.degree x) + 2 * ∑ x ∈ Hᶜ \ R, (G.neighborFinset x ∩ H).card := by
  let X := Hᶜ \ R
  have move (U : Finset (Fin 25)) (ux : U ⊆ X) :
      89 + (∑ x ∈ U, G.degree x) ≤ G.edgeFinset.card +
        2 * (∑ x ∈ U, (G.neighborFinset x ∩ H).card) +
        (∑ x ∈ U, (G.neighborFinset x ∩ U).card) := by
    have d : Disjoint H U := disjoint_left.mpr fun _ h h' =>
      mem_compl.mp (mem_sdiff.mp (ux h')).1 h
    have z := move_bound G H hi bad ∅ U (empty_subset _) d
    simp only [wt,inter_empty,card_empty,mul_zero,add_zero,sum_empty,
      sum_add_distrib,← mul_sum] at z
    omega
  obtain ⟨S,ss,loss⟩ := nine_loss G tf X size
  have a := move S ss
  have b := move (X \ S) sdiff_subset
  have c := sum_sdiff ss (f := fun x => (G.neighborFinset x ∩ H).card)
  have d := sum_sdiff ss (f := fun x => G.degree x)
  have e := sum_sdiff sub (f := fun x => G.degree x)
  have z := sum_add_sum_compl H (fun x => G.degree x)
  rw [sum_degrees_eq_twice_card_edges,wt] at z
  change (∑ x ∈ X, G.degree x) + _ = _ at e
  change 46 + 63 ≤ _ + 2 * ∑ x ∈ X, (G.neighborFinset x ∩ H).card
  omega


lemma enumerate_set {V : Type} [DecidableEq V] (U : Finset V) {n : ℕ} (size : U.card = n) :
    ∃ g : Fin n → V, Function.Injective g ∧ univ.image g = U := by
  let e := (equivFinOfCardEq size).symm
  let g := fun i => (e i).val
  have gi : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
  refine ⟨g,gi,eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => (e i).property)) ?_⟩
  rw [card_image_of_injective _ gi,card_univ,Fintype.card_fin,size]

/-- Orient each edge of the given pairing toward its endpoint with the
smaller support. This avoids any choice of a new matching. -/
lemma orient_matching (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H : Finset (Fin 25)) (size : H.card = 7)
    (Y : Finset (Fin 25)) (sub : Y ⊆ Hᶜ) (yc : Y.card = 9)
    (f : Fin 25 → Fin 25) (fi : Set.InjOn f Y) (onto : Y.image f = Hᶜ \ Y)
    (sides : ∀ y ∈ Y, ∀ h ∈ H, G.Adj h (f y) ↔ ¬ G.Adj h y) :
    let R := Hᶜ.filter fun x => 4 ≤ (G.neighborFinset x ∩ H).card
    let X := Hᶜ \ R
    R.card = 9 → X.card = 9 →
    ∃ x r : Fin 9 → Fin 25, Function.Injective x ∧ Function.Injective r ∧
    univ.image x = X ∧ univ.image r = R ∧
    (∀ i, ∀ h ∈ H, G.Adj h (r i) ↔ ¬ G.Adj h (x i)) := by
  intro R X rc xc
  obtain ⟨y,yi,ye⟩ := enumerate_set Y yc
  have ym (i) : y i ∈ Y := ye ▸ mem_image_of_mem y (mem_univ i)
  have fm (i) : f (y i) ∈ Hᶜ \ Y := onto ▸ mem_image_of_mem f (ym i)
  have sep (i j) : y i ≠ f (y j) := fun e => (mem_sdiff.mp (fm j)).2 (e ▸ ym i)
  have inj (i j) (e : f (y i) = f (y j)) : i = j := yi (fi (ym i) (ym j) e)
  let s := fun v => (G.neighborFinset v ∩ H).card
  have seven (i) : s (f (y i)) + s (y i) = 7 := by
    have t : G.neighborFinset (f (y i)) ∩ H = H \ G.neighborFinset (y i) := by
      ext h
      rw [mem_inter,mem_sdiff,mem_neighborFinset,mem_neighborFinset,
        G.adj_comm (f (y i)) h,G.adj_comm (y i) h]
      by_cases hh : h ∈ H
      · simp only [sides (y i) (ym i) h hh,hh,and_true,true_and]
      · simp [hh]
    unfold s
    rw [t,inter_comm,card_sdiff_add_card_inter,size]
  let x := fun i => if 4 ≤ s (y i) then f (y i) else y i
  let r := fun i => if 4 ≤ s (y i) then y i else f (y i)
  have ix : Function.Injective x := by
    intro i j eq
    dsimp [x] at eq
    split_ifs at eq
    · exact inj _ _ eq
    · exact (sep j i eq.symm).elim
    · exact (sep i j eq).elim
    · exact yi eq
  have ir : Function.Injective r := by
    intro i j eq
    dsimp [r] at eq
    split_ifs at eq
    · exact yi eq
    · exact (sep i j eq).elim
    · exact (sep j i eq.symm).elim
    · exact inj _ _ eq
  have xy (i) : x i ∈ X ∧ r i ∈ R := by
    have a := sub (ym i)
    have b := (mem_sdiff.mp (fm i)).1
    have c := seven i
    change x i ∈ Hᶜ \ (Hᶜ.filter fun z => 4 ≤ s z) ∧ r i ∈ Hᶜ.filter fun z => 4 ≤ s z
    dsimp only [x,r]
    split_ifs <;> simp only [mem_sdiff,mem_filter,a,b,true_and] <;> omega
  refine ⟨x,r,ix,ir,eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => (xy i).1)) ?_,
    eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => (xy i).2)) ?_,?_⟩
  · rw [card_image_of_injective _ ix,card_univ,Fintype.card_fin,xc]
  · rw [card_image_of_injective _ ir,card_univ,Fintype.card_fin,rc]
  · intro i h hh
    dsimp only [x,r]
    split_ifs <;> simp only [sides (y i) (ym i) h hh,not_not]


/-- The intersection with the neighbourhood of b counts agreements of the
two rows, since they each choose exactly one point in each pair. -/
lemma label_rows (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (b : Fin 7 → Fin 25) (x r : Fin 9 → Fin 25)
    (xi : Function.Injective x) (ri : Function.Injective r)
    (sep : ∀ i j, x i ≠ r j) (nine : ∀ a, G.degree (b a) = 9)
    (A : Fin 9 → Finset (Fin 7)) (ax : ∀ i a, a ∈ A i ↔ G.Adj (b a) (x i))
    (ar : ∀ i a, G.Adj (b a) (r i) ↔ a ∉ A i) (a : Fin 7) :
    let y := fun i => if a ∈ A i then x i else r i
    Function.Injective y ∧ univ.image y = G.neighborFinset (b a) ∧
    ∀ g, (G.neighborFinset (b g) ∩ G.neighborFinset (b a)).card =
      (univ.filter fun i => a ∈ A i ↔ g ∈ A i).card := by
  intro y
  have yi : Function.Injective y := by
    intro i j e
    dsimp only [y] at e
    split_ifs at e
    · exact xi e
    · exact (sep i j e).elim
    · exact (sep j i e.symm).elim
    · exact ri e
  have eq : univ.image y = G.neighborFinset (b a) := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro i _
      rw [mem_neighborFinset]
      unfold y
      split
      · exact (ax _ _).mp ‹_›
      · exact (ar _ _).mpr ‹_›
    · rw [card_image_of_injective _ yi,card_univ,Fintype.card_fin,
        card_neighborFinset_eq_degree,nine]
  refine ⟨yi,eq,fun g => ?_⟩
  have hit (i) : y i ∈ G.neighborFinset (b g) ↔ (a ∈ A i ↔ g ∈ A i) := by
    rw [mem_neighborFinset]
    by_cases e : a ∈ A i
    · simp [y,e,← ax i g]
    · simp [y,e,ar]
  have same : G.neighborFinset (b g) ∩ G.neighborFinset (b a) =
      (univ.filter fun i => a ∈ A i ↔ g ∈ A i).image y := by
    rw [← eq]
    ext z
    simp only [mem_inter,mem_image,mem_univ,true_and,mem_filter]
    constructor
    · rintro ⟨h, i, rfl⟩
      exact ⟨i,(hit i).mp h,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨(hit i).mpr h,i,rfl⟩
  rw [same,card_image_of_injective _ yi]

lemma encode_support (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H : Finset (Fin 25)) (b : Fin 7 → Fin 25) (bi : Function.Injective b)
    (be : univ.image b = H) (z : Fin 25) :
    (G.neighborFinset z ∩ H).card = (univ.filter fun a => G.Adj (b a) z).card := by
  have eq : G.neighborFinset z ∩ H = (univ.filter fun a => G.Adj (b a) z).image b := by
    rw [← be]
    ext v
    simp only [mem_inter,mem_image,mem_univ,true_and,mem_filter,mem_neighborFinset]
    constructor
    · rintro ⟨h,a,rfl⟩
      exact ⟨a,h.symm,rfl⟩
    · rintro ⟨a,h,rfl⟩
      exact ⟨h.symm,a,rfl⟩
  rw [eq,card_image_of_injective _ bi]

lemma label_incidence (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (H R : Finset (Fin 25))
    (ind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y)
    (b : Fin 7 → Fin 25) (x r : Fin 9 → Fin 25)
    (xe : univ.image x = Hᶜ \ R) (re : univ.image r = R)
    (A : Fin 9 → Finset (Fin 7)) (ax : ∀ i a, a ∈ A i ↔ G.Adj (b a) (x i))
    (ar : ∀ i a, G.Adj (b a) (r i) ↔ a ∉ A i)
    (sr : ∀ i, (G.neighborFinset (r i) ∩ H).card = 7 - (A i).card)
    (i : Fin 9) :
    G.degree (r i) ≤ 7 - (A i).card + (univ.filter fun j => A j ⊆ A i).card := by
  let B := univ.filter fun j => A j ⊆ A i
  have rm : r i ∈ R := re ▸ mem_image_of_mem r (mem_univ i)
  have inc : G.neighborFinset (r i) \ H ⊆ B.image x := by
    intro z hz
    obtain ⟨adj,miss⟩ := mem_sdiff.mp hz
    have rz := (G.mem_neighborFinset _ _).mp adj
    have xz : z ∈ Hᶜ \ R := mem_sdiff.mpr ⟨mem_compl.mpr miss,fun m => ind _ rm _ m rz⟩
    rw [← xe] at xz
    obtain ⟨j,_,rfl⟩ := mem_image.mp xz
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    intro a ha
    by_contra miss'
    exact independent_neighbors G tf (b a) (r i) ((G.mem_neighborFinset _ _).mpr ((ar i a).mpr miss'))
      (x j) ((G.mem_neighborFinset _ _).mpr ((ax j a).mp ha)) rz
  have e := card_sdiff_add_card_inter (G.neighborFinset (r i)) H
  rw [sr,card_neighborFinset_eq_degree] at e
  have v : (G.neighborFinset (r i) \ H).card ≤ B.card :=
    (card_le_card inc).trans card_image_le
  change _ ≤ _ + B.card
  omega


lemma shifted_rows (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (H : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (wt : (∑ z ∈ H, G.degree z) = 63)
    (b : Fin 7 → Fin 25) (bi : Function.Injective b) (be : univ.image b = H)
    (nine : ∀ a, G.degree (b a) = 9)
    (limit : ∀ a, (∑ z ∈ G.neighborFinset (b a), G.degree z) + 31 ≤ G.edgeFinset.card)
    (x r : Fin 9 → Fin 25) (xi : Function.Injective x) (ri : Function.Injective r)
    (sep : ∀ i j, x i ≠ r j) (A : Fin 9 → Finset (Fin 7))
    (ax : ∀ i a, a ∈ A i ↔ G.Adj (b a) (x i))
    (ar : ∀ i a, G.Adj (b a) (r i) ↔ a ∉ A i)
    (sx : ∀ i, (G.neighborFinset (x i) ∩ H).card = (A i).card)
    (sr : ∀ i, (G.neighborFinset (r i) ∩ H).card = 7 - (A i).card)
    (a : Fin 7) :
    let u := fun i => G.degree (x i)
    let v := fun i => G.degree (r i)
    let w := ∑ i, if a ∈ A i then u i else v i
    let c := fun g => (univ.filter fun i => a ∈ A i ↔ g ∈ A i).card
    w + 31 ≤ G.edgeFinset.card ∧
    80 + (∑ i, if a ∈ A i then u i + 2 - 2 * (A i).card
      else v i + 2 - 2 * (7 - (A i).card)) ≤ G.edgeFinset.card ∧
    w + 26 + (∑ g : Fin 7, (9 - 2 * c g)) ≤ G.edgeFinset.card := by
  intro u v w c
  let y := fun i => if a ∈ A i then x i else r i
  obtain ⟨yi,ye,agreements⟩ := label_rows G b x r xi ri sep nine A ax ar a
  change Function.Injective y at yi
  change univ.image y = G.neighborFinset (b a) at ye
  have eq : (∑ z ∈ G.neighborFinset (b a), G.degree z) = w := by
    rw [← ye,sum_image yi.injOn]
    refine sum_congr rfl ?_
    intro i _
    by_cases h : a ∈ A i
    · rw [if_pos h]
      exact congrArg (fun z => G.degree z) (show y i = x i by unfold y; rw [if_pos h])
    · rw [if_neg h]
      exact congrArg (fun z => G.degree z) (show y i = r i by unfold y; rw [if_neg h])
  have bh : b a ∈ H := be ▸ mem_image_of_mem b (mem_univ a)
  have dis : Disjoint H (G.neighborFinset (b a)) :=
    disjoint_left.mpr fun z hz hn => hi _ bh _ hz ((G.mem_neighborFinset _ _).mp hn)
  refine ⟨by rw [← eq]; exact limit a,?_,?_⟩
  · have mv := shift_independent G H hi bad {b a} (G.neighborFinset (b a))
      (singleton_subset_iff.mpr bh) dis (independent_neighbors G tf _)
    rw [wt,sum_singleton,nine,← ye,sum_image yi.injOn] at mv
    have val (i) (_ : i ∈ (univ : Finset (Fin 9))) :
        G.degree (y i) + 2 * (G.neighborFinset (y i) ∩ {b a}).card -
          2 * (G.neighborFinset (y i) ∩ H).card =
        if a ∈ A i then u i + 2 - 2 * (A i).card
          else v i + 2 - 2 * (7 - (A i).card) := by
      have hm : y i ∈ G.neighborFinset (b a) := ye ▸ mem_image_of_mem y (mem_univ i)
      have z : b a ∈ G.neighborFinset (y i) :=
        (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hm).symm
      rw [inter_eq_right.mpr (singleton_subset_iff.mpr z),card_singleton,mul_one]
      by_cases h : a ∈ A i
      · have e : y i = x i := by unfold y; rw [if_pos h]
        rw [e,if_pos h,sx]
      · have e : y i = r i := by unfold y; rw [if_neg h]
        rw [e,if_neg h,sr]
    rw [sum_congr rfl val] at mv
    omega
  · have mv := shift_independent G (G.neighborFinset (b a)) (independent_neighbors G tf _)
      bad ∅ H (empty_subset _) dis.symm hi
    rw [eq,← be,sum_image bi.injOn,sum_empty,add_zero] at mv
    simp only [inter_empty,card_empty,mul_zero,add_zero,nine,agreements] at mv
    exact mv


lemma incidence_total (A : Fin 9 → Finset (Fin 7)) (v : Fin 9 → ℕ)
    (sizes : ∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3)
    (cap : ∀ i, v i ≤ 8)
    (budget : 109 ≤ (∑ i, v i) + 2 * ∑ i, (A i).card)
    (inc : ∀ i, v i ≤ 7 - (A i).card + (univ.filter fun j => A j ⊆ A i).card) :
    46 ≤ (∑ i, ((A i).card +
      min (1 + (A i).card) (univ.filter fun j => A j ⊆ A i).card)) := by
  have point (i) (_ : i ∈ (univ : Finset (Fin 9))) :
      v i + 2 * (A i).card ≤ 7 + ((A i).card +
        min (1 + (A i).card) (univ.filter fun j => A j ⊆ A i).card) := by
    have := sizes i
    have := cap i
    have := inc i
    omega
  have z := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at z ⊢
  omega

/-- Add the degree of the complementary endpoint of each pair on row a
to its potential gain on row g. A disagreement charges the full gain,
while agreements can be dropped. Both graph parameters then cancel. -/
lemma cancel_degrees (A : Fin 9 → Finset (Fin 7)) (u v : Fin 9 → ℕ) (m : ℕ)
    (bot : 97 ≤ m)
    (cap : ∀ i, 3 ≤ u i ∧ u i ≤ 8 ∧ 3 ≤ v i ∧ v i ≤ 8)
    (total : (∑ i, u i) + (∑ i, v i) + 63 = 2 * m)
    (rows : ∀ a : Fin 7,
      let w := ∑ i, if a ∈ A i then u i else v i
      let c := fun g => (univ.filter fun i => a ∈ A i ↔ g ∈ A i).card
      w + 31 ≤ m ∧
      80 + (∑ i, if a ∈ A i then u i + 2 - 2 * (A i).card
        else v i + 2 - 2 * (7 - (A i).card)) ≤ m ∧
      w + 26 + (∑ g : Fin 7, (9 - 2 * c g)) ≤ m)
    (a : Fin 7) :
    let p := ∑ b : Fin 7, (9 - 2 * (univ.filter fun i => a ∈ A i ↔ b ∈ A i).card)
    p ≤ 12 ∧ ∀ g : Fin 7,
      p + (∑ i, if g ∈ A i then (if a ∈ A i then 0 else 10 - 2 * (A i).card)
        else (if a ∈ A i then 10 - 2 * (7 - (A i).card) else 0)) ≤ 29 := by
  intro p
  let opp := fun i => if a ∈ A i then v i else u i
  have sums : (∑ i, if a ∈ A i then u i else v i) + (∑ i, opp i) =
      (∑ i, u i) + (∑ i, v i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold opp
    split <;> omega
  have low : m + p ≤ (∑ i, opp i) + 37 := by
    have z : (∑ i, if a ∈ A i then u i else v i) + 26 + p ≤ m := (rows a).2.2
    omega
  constructor
  · have bound (i) (_ : i ∈ (univ : Finset (Fin 9))) : opp i ≤ 8 := by
      have := cap i
      unfold opp
      split <;> omega
    have z := sum_le_sum bound
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at z
    omega
  intro g
  have localBound (i) (_ : i ∈ (univ : Finset (Fin 9))) :
      opp i + (if g ∈ A i then (if a ∈ A i then 0 else 10 - 2 * (A i).card)
        else (if a ∈ A i then 10 - 2 * (7 - (A i).card) else 0)) ≤
      8 + (if g ∈ A i then u i + 2 - 2 * (A i).card
        else v i + 2 - 2 * (7 - (A i).card)) := by
    have := cap i
    unfold opp
    split_ifs <;> omega
  have z := sum_le_sum localBound
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at z
  have upper := (rows g).2.1
  omega


set_option maxHeartbeats 920000 in
theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2.H3 := by
  intro single large G inst tf _ bot top degree _ bad sep lim H size _ Y sub yc f fi onto _
    sides s R X P Q bounds rc xc ri _ _ _
  have nine (a) (ha : a ∈ H) : G.degree a = 9 := (mem_filter.mp ha).2
  have hi (a) (ha : a ∈ H) (b) (hb : b ∈ H) (e : G.Adj a b) : False := by
    have := sep a b e (nine a ha)
    have := nine b hb
    omega
  have cap (z) (hz : z ∈ Hᶜ) : G.degree z ≤ 8 := by
    have ne : G.degree z ≠ 9 := fun e => mem_compl.mp hz (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := (degree z).2
    omega
  have wt : (∑ z ∈ H, G.degree z) = 63 := by
    rw [sum_congr rfl nine,sum_const,size,smul_eq_mul]
  have rsub : R ⊆ Hᶜ := filter_subset _ _
  obtain ⟨x,r,xi,ri',xe,re,pair⟩ := orient_matching G H size Y sub yc f fi onto sides rc xc
  change univ.image x = X at xe
  change univ.image r = R at re
  have xm (i) : x i ∈ X := xe ▸ mem_image_of_mem x (mem_univ i)
  have rm (i) : r i ∈ R := re ▸ mem_image_of_mem r (mem_univ i)
  have apart (i j) : x i ≠ r j := fun e => (mem_sdiff.mp (xm i)).2 (e.symm ▸ rm j)
  obtain ⟨b,bi,be⟩ := enumerate_set H size
  have bh (a) : b a ∈ H := be ▸ mem_image_of_mem b (mem_univ a)
  let A := fun i => univ.filter fun a => G.Adj (b a) (x i)
  let u := fun i => G.degree (x i)
  let v := fun i => G.degree (r i)
  have ax (i a) : a ∈ A i ↔ G.Adj (b a) (x i) := by simp [A]
  have ar (i a) : G.Adj (b a) (r i) ↔ a ∉ A i := by rw [pair i _ (bh a),ax]
  have sx (i) : (G.neighborFinset (x i) ∩ H).card = (A i).card :=
    encode_support G H b bi be (x i)
  have sr (i) : (G.neighborFinset (r i) ∩ H).card = 7 - (A i).card := by
    rw [encode_support G H b bi be]
    have eq : (univ.filter fun a => G.Adj (b a) (r i)) = (A i)ᶜ := by
      ext a
      simp only [mem_filter,mem_univ,true_and,ar,mem_compl]
    rw [eq,card_compl,Fintype.card_fin]
  have abc (i) : 1 ≤ (A i).card ∧ (A i).card ≤ 3 := by
    obtain ⟨z,h⟩ := mem_sdiff.mp (xm i)
    have lo : 1 ≤ (G.neighborFinset (x i) ∩ H).card := (bounds _ z).1
    have up : ¬ 4 ≤ (G.neighborFinset (x i) ∩ H).card :=
      fun g => h (mem_filter.mpr ⟨z,g⟩)
    rw [sx] at lo up
    omega
  have ub (i) : 3 ≤ u i ∧ u i ≤ 8 ∧ 3 ≤ v i ∧ v i ≤ 8 :=
    ⟨(degree _).1,cap _ (mem_sdiff.mp (xm i)).1,(degree _).1,cap _ (rsub (rm i))⟩
  have totals : (∑ i, u i) + (∑ i, v i) + 63 = 2 * G.edgeFinset.card := by
    have e := sum_sdiff rsub (f := fun z => G.degree z)
    change (∑ z ∈ X, G.degree z) + _ = _ at e
    rw [← xe,← re,sum_image xi.injOn,sum_image ri'.injOn] at e
    have z := sum_add_sum_compl H (fun w => G.degree w)
    rw [sum_degrees_eq_twice_card_edges,wt] at z
    exact (congrArg (· + 63) e).trans ((add_comm _ _).trans z)
  have budget : 109 ≤ (∑ i, v i) + 2 * ∑ i, (A i).card := by
    have k := cross_budget G tf bad H R hi rsub xc wt
    change 109 ≤ (∑ z ∈ R, G.degree z) + 2 * ∑ z ∈ X, (G.neighborFinset z ∩ H).card at k
    rw [← re,← xe,sum_image ri'.injOn,sum_image xi.injOn,sum_congr rfl (fun i _ => sx i)] at k
    exact k
  have sublabels := label_incidence G tf H R ri b x r xe re A ax ar sr
  have rows := shifted_rows G tf bad H hi wt b bi be (fun a => nine _ (bh a))
    (fun a => (lim _).1 (nine _ (bh a))) x r xi ri' apart A ax ar sx sr
  have label_sum := incidence_total A v abc (fun i => (ub i).2.2.2) budget sublabels
  have pairs := cancel_degrees A u v _ bot ub totals rows
  by_cases h : ∃ i, (A i).card = 1
  · exact single A h abc label_sum pairs
  · refine large A ?_ label_sum pairs
    intro i
    have lo := abc i
    have ne : (A i).card ≠ 1 := fun e => h ⟨i,e⟩
    omega

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2_H3_R1
