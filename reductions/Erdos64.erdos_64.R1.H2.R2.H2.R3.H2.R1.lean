import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R3

-- Reduction Erdos64.erdos_64.R1.H2.R2.H2.R3.H2.R1 of step Erdos64.erdos_64.R1.H2.R2.H2.R3.H2
-- Credit: @chaplinkyle

/- Structural reduction of the 4-regular C_4-free every-vertex-in-a-triangle leaf
(R1.H2.R2.H2.R3.H2):
1. If every edge lies in a triangle, E64L.main_tri immediately produces a 2^k-cycle.
   Thus there exists a triangle-free edge (u0, v0).
2. Restricting to the connected component of u0 preserves 4-regularity, C_4-freeness,
   every-vertex-in-a-triangle, and the no-all-triangle-edge-cycle property, while giving
   connectivity, bridgelessness (by handshaking parity), and 13 <= |W| (by the C_4-free
   second-neighborhood bound).
3. Splitting on whether some vertex has all 4 incident edges in triangles (a bowtie):
   - H1 (no bowties): every vertex lies in a unique triangle, so triangles partition W into
     disjoint 3-sets, proving 3 ∣ |W| and hence 15 <= |W|.
   - H2 (has a bowtie): connected, bridgeless, |W| >= 13, with both a bowtie vertex and
     a triangle-free edge. -/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3_H2_R1

open SimpleGraph
open scoped Classical

private theorem connected_induce_reachable {W : Type} (H : SimpleGraph W) (v0 : W) :
    (H.induce {w : W | H.Reachable v0 w}).Connected := by
  have : Nonempty {w : W | H.Reachable v0 w} := ⟨⟨v0, Reachable.refl v0⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p⟩ := x.2.symm.trans y.2
  exact ⟨p.induce {w : W | H.Reachable v0 w} (fun z hz => x.2.trans (p.takeUntil z hz).reachable)⟩

private theorem degree_induce_reachable {W : Type} (H : SimpleGraph W)
    [Fintype W] [DecidableRel H.Adj] (v0 : W)
    (u : {w : W | H.Reachable v0 w}) :
    (H.induce {w : W | H.Reachable v0 w}).degree u = H.degree u.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : {w : W | H.Reachable v0 w}) _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro w hw
    rw [mem_neighborFinset] at hw
    exact ⟨⟨w, u.2.trans hw.reachable⟩, (mem_neighborFinset _ _ _).mpr hw, rfl⟩

private theorem bridgeless_of_four_regular {W : Type} (H : SimpleGraph W)
    [Fintype W] [DecidableRel H.Adj]
    (h4 : ∀ v, H.degree v = 4)
    {a b : W} (hab : H.Adj a b) :
    ¬ H.IsBridge s(a, b) := by
  intro hbr
  let K := H.deleteEdges {s(a, b)}
  have hnotreach : ¬ K.Reachable a b := by
    rw [isBridge_iff] at hbr
    exact hbr
  let S : Set W := {w : W | K.Reachable a w}
  let G := K.induce S
  have haS : a ∈ S := Reachable.refl a
  have hbS : b ∉ S := hnotreach
  have hdegG : ∀ u : S, G.degree u = if u.1 = a then 3 else 4 := by
    intro u
    rw [← card_neighborFinset_eq_degree]
    by_cases hua : u.1 = a
    · rw [if_pos hua]
      have hcard : ((H.neighborFinset a).erase b).card = 3 := by
        rw [Finset.card_erase_of_mem ((mem_neighborFinset H a b).mpr hab),
          H.card_neighborFinset_eq_degree, h4 a]
      rw [← hcard]
      refine Finset.card_bij (fun (w : S) _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw
        have hwK : K.Adj u.1 w.1 := hw
        rw [hua] at hwK
        rw [Finset.mem_erase, mem_neighborFinset]
        exact ⟨fun hwb => hbS (hwb ▸ w.2), hwK.1⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro w hw
        rw [Finset.mem_erase, mem_neighborFinset] at hw
        have hKaw : K.Adj a w := by
          refine ⟨hw.2, ?_⟩
          simp [hw.1, H.ne_of_adj hab]
        refine ⟨⟨w, hKaw.reachable⟩, ?_, rfl⟩
        rw [mem_neighborFinset]
        show K.Adj u.1 w
        rw [hua]
        exact hKaw
    · rw [if_neg hua]
      have hcard : (H.neighborFinset u.1).card = 4 := by
        rw [H.card_neighborFinset_eq_degree, h4 u.1]
      rw [← hcard]
      have hub : u.1 ≠ b := fun h => hbS (h ▸ u.2)
      refine Finset.card_bij (fun (w : S) _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw ⊢
        exact hw.1
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro w hw
        rw [mem_neighborFinset] at hw
        have hKuw : K.Adj u.1 w := by
          refine ⟨hw, ?_⟩
          simp [hua, hub]
        exact ⟨⟨w, u.2.trans hKuw.reachable⟩, (mem_neighborFinset _ _ _).mpr hKuw, rfl⟩
  have hsum_even : Even (∑ u : S, G.degree u) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have hsum_val : ∑ u : S, G.degree u = 3 + 4 * ((Finset.univ : Finset S).card - 1) := by
    have ha_mem : (⟨a, haS⟩ : S) ∈ (Finset.univ : Finset S) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ ha_mem, hdegG ⟨a, haS⟩, if_pos rfl]
    have hrest : ∑ u ∈ (Finset.univ : Finset S).erase ⟨a, haS⟩, G.degree u =
        4 * ((Finset.univ : Finset S).card - 1) := by
      calc ∑ u ∈ (Finset.univ : Finset S).erase ⟨a, haS⟩, G.degree u
          = ∑ _u ∈ (Finset.univ : Finset S).erase ⟨a, haS⟩, 4 := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.mem_erase] at hu
            rw [hdegG u, if_neg (fun h => hu.1 (Subtype.ext h))]
        _ = 4 * ((Finset.univ : Finset S).erase ⟨a, haS⟩).card := by simp [mul_comm]
        _ = 4 * ((Finset.univ : Finset S).card - 1) := by rw [Finset.card_erase_of_mem ha_mem]
    rw [hrest]
  rw [hsum_val] at hsum_even
  obtain ⟨k, hk⟩ := hsum_even
  omega

private theorem card_ge_thirteen {W : Type} (H : SimpleGraph W)
    [Fintype W] [DecidableRel H.Adj]
    (h4 : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (v : W) :
    13 ≤ Fintype.card W := by
  let N1 := H.neighborFinset v
  let f : W → Finset W := fun u => (H.neighborFinset u).filter (fun w => w ≠ v ∧ w ∉ N1)
  let N2 := N1.biUnion f
  have hvN1 : v ∉ N1 := by simp [N1, mem_neighborFinset]
  have hvN2 : v ∉ N2 := by
    simp only [N2, f, Finset.mem_biUnion, Finset.mem_filter]
    rintro ⟨_, _, _, hne, _⟩
    exact hne rfl
  have hdisj12 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [N2, f, Finset.mem_biUnion, Finset.mem_filter] at hw2
    obtain ⟨_, _, _, _, hnot⟩ := hw2
    exact hnot hw1
  have hpw : (N1 : Set W).PairwiseDisjoint f := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [f, Finset.mem_filter, mem_neighborFinset] at hw1 hw2
    rw [Finset.mem_coe, mem_neighborFinset] at hu1 hu2
    rcases hc4 u1 v u2 w hu1.symm hu2 hw2.1 hw1.1.symm with h | h
    · exact hne h
    · exact hw1.2.1 h.symm
  have hfu : ∀ u ∈ N1, 2 ≤ (f u).card := by
    intro u hu
    rw [mem_neighborFinset] at hu
    have hinter_le : ((H.neighborFinset u) ∩ N1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w1 hw1 w2 hw2
      simp only [Finset.mem_inter, N1, mem_neighborFinset] at hw1 hw2
      rcases hc4 v w1 u w2 hw1.2 hw1.1.symm hw2.1 hw2.2.symm with h | h
      · exact False.elim (hu.ne h)
      · exact h
    have hsub : H.neighborFinset u ⊆ f u ∪ ({v} ∪ ((H.neighborFinset u) ∩ N1)) := by
      intro w hw
      by_cases hwv : w = v
      · simp [hwv]
      · by_cases hwN1 : w ∈ N1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwN1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwv, hwN1⟩)
    have hcard_le := Finset.card_le_card hsub
    have h4u : (H.neighborFinset u).card = 4 := by rw [H.card_neighborFinset_eq_degree, h4 u]
    have h1 := Finset.card_union_le (f u) ({v} ∪ ((H.neighborFinset u) ∩ N1))
    have h2 := Finset.card_union_le ({v} : Finset W) ((H.neighborFinset u) ∩ N1)
    simp only [Finset.card_singleton] at h2
    omega
  have hN2card : 2 * N1.card ≤ N2.card := by
    rw [Finset.card_biUnion hpw]
    calc 2 * N1.card = ∑ _u ∈ N1, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ N1, (f u).card := Finset.sum_le_sum hfu
  have hdisj_v : Disjoint ({v} : Finset W) (N1 ∪ N2) := by
    simp [hvN1, hvN2]
  have htot : ({v} ∪ (N1 ∪ N2)).card ≤ Fintype.card W := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj_v, Finset.card_singleton,
    Finset.card_union_of_disjoint hdisj12] at htot
  have hN1 : N1.card = 4 := by rw [H.card_neighborFinset_eq_degree, h4 v]
  omega

/-- If no vertex is a bowtie (every vertex has at least one triangle-free incident edge)
in a 4-regular C_4-free graph where every vertex lies in a triangle, then triangles
partition the vertex set into disjoint 3-sets, so 3 ∣ |W|. -/
private theorem three_dvd_card_of_no_bowtie {W : Type} (H : SimpleGraph W)
    [Fintype W] [DecidableRel H.Adj]
    (h4 : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hall : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b)
    (hnobow : ∀ v, ∃ u, H.Adj v u ∧ ¬ ∃ w, H.Adj v w ∧ H.Adj w u) :
    3 ∣ Fintype.card W := by
  -- First, any vertex v lies in a unique triangle: if {v, a, b} and {v, c, d} are triangles,
  -- then {a, b} = {c, d} (otherwise v has 4 distinct neighbors paired into 2 triangles, a bowtie).
  have huniq : ∀ v a b c d, H.Adj v a → H.Adj v b → H.Adj a b →
      H.Adj v c → H.Adj v d → H.Adj c d → c = a ∨ c = b := by
    intro v a b c d hva hvb hab hvc hvd hcd
    by_contra hne
    push Not at hne
    obtain ⟨hca, hcb⟩ := hne
    have hda : d ≠ a := by
      rintro rfl
      rcases hc4 v b d c hvb hab.symm hcd.symm hvc.symm with h | h
      · exact hvd.ne h
      · exact hcb h.symm
    have hdb : d ≠ b := by
      rintro rfl
      rcases hc4 v a d c hva hab hcd.symm hvc.symm with h | h
      · exact hvd.ne h
      · exact hca h.symm
    have hsub : ({a, b, c, d} : Finset W) ⊆ H.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({a, b, c, d} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcd.ne]
      · simp [hcb.symm, hdb.symm]
      · simp [hab.ne, hca.symm, hda.symm]
    have heq : ({a, b, c, d} : Finset W) = H.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [H.card_neighborFinset_eq_degree, h4 v, hcard4])
    obtain ⟨u, hvu, hnou⟩ := hnobow v
    have hu : u ∈ ({a, b, c, d} : Finset W) := by
      rw [heq, mem_neighborFinset]; exact hvu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hnou ⟨b, hvb, hab.symm⟩
    · exact hnou ⟨a, hva, hab⟩
    · exact hnou ⟨d, hvd, hcd.symm⟩
    · exact hnou ⟨c, hvc, hcd⟩
  -- Equivalence relation: same triangle
  let r : W → W → Prop := fun x y => x = y ∨ (H.Adj x y ∧ ∃ w, H.Adj x w ∧ H.Adj w y)
  have hr_refl : ∀ x, r x x := fun _ => Or.inl rfl
  have hr_symm : ∀ x y, r x y → r y x := by
    rintro x y (rfl | ⟨hxy, w, hxw, hwy⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hxy.symm, w, hwy.symm, hxw.symm⟩
  have hr_trans : ∀ x y z, r x y → r y z → r x z := by
    rintro x y z (rfl | ⟨hxy, w1, hxw1, hw1y⟩) h2
    · exact h2
    · rcases h2 with rfl | ⟨hyz, w2, hyw2, hw2z⟩
      · exact Or.inr ⟨hxy, w1, hxw1, hw1y⟩
      · rcases huniq y x w1 z w2 hxy.symm hw1y.symm hxw1 hyz hyw2 hw2z.symm with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨hxw1, y, hxy, hw1y.symm⟩
  let S : Setoid W := ⟨r, ⟨hr_refl, fun h => hr_symm _ _ h, fun h1 h2 => hr_trans _ _ _ h1 h2⟩⟩
  let Q := Quotient S
  have hfiber : ∀ q : Q, (Finset.univ.filter (fun x : W => Quotient.mk S x = q)).card = 3 := by
    intro q
    induction q using Quotient.inductionOn with
    | h v =>
      obtain ⟨a, b, hva, hvb, hab⟩ := hall v
      have heq : Finset.univ.filter (fun x : W => Quotient.mk S x = Quotient.mk S v) = {v, a, b} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hrx
          rcases hrx with rfl | ⟨hxv, w, hxw, hwv⟩
          · exact Or.inl rfl
          · rcases huniq v a b x w hva hvb hab hxv.symm hwv.symm hxw with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨hva.symm, b, hab, hvb.symm⟩
          · exact Or.inr ⟨hvb.symm, a, hab.symm, hva.symm⟩
      rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hab.ne]
      · simp [hva.ne, hvb.ne]
  have hsum : Fintype.card W = ∑ q : Q, (Finset.univ.filter (fun x : W => Quotient.mk S x = q)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Quotient.mk S)
      (t := (Finset.univ : Finset Q)) (fun _ _ => Finset.mem_univ _)]
  rw [hsum]
  have h3 : ∑ q : Q, (Finset.univ.filter (fun x : W => Quotient.mk S x = q)).card = 3 * Fintype.card Q := by
    calc ∑ q : Q, (Finset.univ.filter (fun x : W => Quotient.mk S x = q)).card
        = ∑ _q : Q, 3 := Finset.sum_congr rfl fun q _ => hfiber q
      _ = 3 * Fintype.card Q := by simp [mul_comm]
  rw [h3]
  exact ⟨Fintype.card Q, rfl⟩

/-- Connected bridgeless 4-regular C_4-free graphs of order >= 15 with 3 ∣ |W|,
where every vertex lies in a unique triangle (no bowtie) and no cycle of length >= 5
has all its edges in triangles. -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected →
    15 ≤ Fintype.card W →
    3 ∣ Fintype.card W →
    (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b) →
    (∀ v, ∃ u, H.Adj v u ∧ ¬ ∃ w, H.Adj v w ∧ H.Adj w u) →
    (∀ n, 5 ≤ n → ∀ x : ℕ → W, (∀ k, x (k + n) = x k) → (∀ k, H.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ k, ¬ ∃ w, H.Adj (x k) w ∧ H.Adj w (x (k + 1))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Connected bridgeless 4-regular C_4-free graphs of order >= 13 where every vertex lies in a
triangle, some vertex is a bowtie (all 4 incident edges in triangles), some edge is triangle-free,
and no cycle of length >= 5 has all its edges in triangles. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected →
    13 ≤ Fintype.card W →
    (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b) →
    (∃ v, ∀ u, H.Adj v u → ∃ w, H.Adj v w ∧ H.Adj w u) →
    (∃ u v, H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ n, 5 ≤ n → ∀ x : ℕ → W, (∀ k, x (k + n) = x k) → (∀ k, H.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ k, ¬ ∃ w, H.Adj (x k) w ∧ H.Adj w (x (k + 1))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3.H2 := by
  intro h1 h2 W H _ _ hne h4 hc4 hall hcyc
  by_cases htr : ∀ u v, H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj w v
  · exact E64L.main_tri (fun v => by rw [h4 v]; omega) hc4 htr
  · push Not at htr
    obtain ⟨u0, v0, huv0, hnouv0⟩ := htr
    let C : Set W := {w : W | H.Reachable u0 w}
    let H' := H.induce C
    let u0' : C := ⟨u0, Reachable.refl u0⟩
    let v0' : C := ⟨v0, huv0.reachable⟩
    have hconn : H'.Connected := connected_induce_reachable H u0
    have h4' : ∀ u : C, H'.degree u = 4 := fun u => by
      rw [degree_induce_reachable H u0 u, h4 u.1]
    have hnob' : ∀ ⦃a b : C⦄, H'.Adj a b → ¬ H'.IsBridge s(a, b) :=
      fun _ _ hab => bridgeless_of_four_regular H' h4' hab
    have hc4' : ∀ a x b y : C, H'.Adj a x → H'.Adj x b → H'.Adj b y → H'.Adj y a → a = b ∨ x = y := by
      intro a x b y hax hxb hby hya
      rcases hc4 a.1 x.1 b.1 y.1 hax hxb hby hya with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    have hall' : ∀ v : C, ∃ a b : C, H'.Adj v a ∧ H'.Adj v b ∧ H'.Adj a b := by
      intro v
      obtain ⟨a, b, hva, hvb, hab⟩ := hall v.1
      exact ⟨⟨a, v.2.trans hva.reachable⟩, ⟨b, v.2.trans hvb.reachable⟩, hva, hvb, hab⟩
    have hcyc' : ∀ n, 5 ≤ n → ∀ x : ℕ → C, (∀ k, x (k + n) = x k) → (∀ k, H'.Adj (x k) (x (k + 1))) →
        (∀ a b, a < n → b < n → x a = x b → a = b) →
        ∃ k, ¬ ∃ w : C, H'.Adj (x k) w ∧ H'.Adj w (x (k + 1)) := by
      intro n hn x hp ha hi
      obtain ⟨k, hk⟩ := hcyc n hn (fun i => (x i).1)
        (fun i => congrArg Subtype.val (hp i))
        (fun i => ha i)
        (fun a b ha' hb' h => hi a b ha' hb' (Subtype.ext h))
      exact ⟨k, fun ⟨w, hw1, hw2⟩ => hk ⟨w.1, hw1, hw2⟩⟩
    have h13 : 13 ≤ Fintype.card C := card_ge_thirteen H' h4' hc4' u0'
    have hsub : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H' := by
      by_cases hbow : ∃ v : C, ∀ u : C, H'.Adj v u → ∃ w : C, H'.Adj v w ∧ H'.Adj w u
      · have htf' : ∃ u v : C, H'.Adj u v ∧ ¬ ∃ w : C, H'.Adj u w ∧ H'.Adj w v :=
          ⟨u0', v0', huv0, fun ⟨w, hw1, hw2⟩ => hnouv0 w.1 hw1 hw2⟩
        exact h2 C H' hconn h13 h4' hnob' hc4' hall' hbow htf' hcyc'
      · push Not at hbow
        have hbow' : ∀ v : C, ∃ u : C, H'.Adj v u ∧ ¬ ∃ w : C, H'.Adj v w ∧ H'.Adj w u :=
          fun v => let ⟨u, h1u, h2u⟩ := hbow v; ⟨u, h1u, fun ⟨w, hw1, hw2⟩ => h2u w hw1 hw2⟩
        have hdvd3 : 3 ∣ Fintype.card C :=
          three_dvd_card_of_no_bowtie H' h4' hc4' hall' hbow'
        have h15 : 15 ≤ Fintype.card C := by
          obtain ⟨q, hq⟩ := hdvd3
          omega
        exact h1 C H' hconn h15 hdvd3 h4' hnob' hc4' hall' hbow' hcyc'
    obtain ⟨k, hk, ⟨f⟩⟩ := hsub
    refine ⟨k, hk, ⟨(Embedding.induce C).toCopy.comp f⟩⟩

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3_H2_R1
