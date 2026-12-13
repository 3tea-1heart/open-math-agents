import OMAReductions.R_Erdos20_erdos_20_R2_H2_R1

/-!
# Multiple intersections or a system of private transversals

In a spread family, pass to a large disjoint neighbourhood whenever possible.
The selected centres form a matching. Otherwise every member meets almost
the entire remaining family. If many of these meetings are singletons for
some centre, keep its singleton neighbours and delete those hitting any
intersection with a previous centre of this second kind. Spread pays for
these deletions, since there is just one forbidden point per previous centre.

Thus the second kind of centre gives a system of pairwise singly intersecting
blocks with no triple point. Every remaining member is a transversal meeting
each block at a private point. The two questions can prescribe their own
precision and the second can prescribe the number of blocks, independently
of the uniformity. A restriction loses only a constant factor of spread.
-/

open Finset

namespace OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R4

/-- The case in which each row has fewer than a reciprocal fraction of
intersections of size zero or one. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ a r : ℕ, 2 ≤ a ∧ 1 ≤ r ∧
    ∀ (n m : ℕ) (F : Finset (Finset (Fin n))),
      2 ≤ m → (∀ B ∈ F, B.card = m) → r ^ m < F.card →
      (∀ T : Finset (Fin n), T.Nonempty →
        r ^ T.card * (F.filter (fun B => T ⊆ B)).card < F.card) →
      (∀ A ∈ F, a * (F.filter (fun B => (A ∩ B).card ≤ 1)).card < F.card) →
      ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset (Fin n), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

/-- The case of spread transversals through private points of a linear
system of blocks. The transversal family has small disjoint neighbourhoods.
The extra blocks are available when choosing the petals. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ t b r : ℕ, k ≤ t ∧ 2 ≤ b ∧ 1 ≤ r ∧
    ∀ (n m : ℕ) (F P : Finset (Finset (Fin n))),
      2 ≤ m → (∀ B ∈ F ∪ P, B.card = m) → r ^ m < F.card →
      (∀ T : Finset (Fin n), T.Nonempty →
        r ^ T.card * (F.filter (fun B => T ⊆ B)).card < F.card) →
      (∀ A ∈ F, b * (F.filter (fun B => A ∩ B = ∅)).card < F.card) →
      P.card = t →
      (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → (X ∩ Y).card = 1) →
      (∀ X ∈ P, ∀ Y ∈ P, ∀ Z ∈ P, X ≠ Y → X ≠ Z → Y ≠ Z → X ∩ Y ∩ Z = ∅) →
      (∀ B ∈ F, ∀ X ∈ P, (X ∩ B).card = 1) →
      (∀ B ∈ F, ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → X ∩ Y ∩ B = ∅) →
      ∃ S ⊆ F ∪ P, S.card = k ∧ ∃ K : Finset (Fin n), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

variable {n : ℕ}

private def Rich (r m : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  r ^ m < F.card ∧ ∀ T : Finset (Fin n), T.Nonempty →
    r ^ T.card * (F.filter (fun B => T ⊆ B)).card < F.card

private lemma restrict_rich {r m c q : ℕ} {G F : Finset (Finset (Fin n))}
    (hg : Rich r m G) (hm : 0 < m) (hc : 1 ≤ c) (hq : c * q ≤ r)
    (hsub : F ⊆ G) (hsize : G.card ≤ c * F.card) : Rich q m F := by
  have bound (d : ℕ) (hd : 0 < d) : c * q ^ d ≤ r ^ d := by
    refine le_trans ?_ (Nat.pow_le_pow_left hq d)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  constructor
  · exact lt_of_mul_lt_mul_left (((bound m hm).trans_lt hg.1).trans_le hsize) (by omega)
  · intro T ht
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le c)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (bound T.card (card_pos.mpr ht))
      (card_le_card (filter_subset_filter _ hsub))).trans_lt ((hg.2 T ht).trans_le hsize)

private def Frame (P F : Finset (Finset (Fin n))) : Prop :=
  (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → (X ∩ Y).card = 1) ∧
  (∀ X ∈ P, ∀ Y ∈ P, ∀ Z ∈ P, X ≠ Y → X ≠ Z → Y ≠ Z → X ∩ Y ∩ Z = ∅) ∧
  (∀ B ∈ F, ∀ X ∈ P, (X ∩ B).card = 1) ∧
  (∀ B ∈ F, ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → X ∩ Y ∩ B = ∅)

private lemma shrink {P F L : Finset (Finset (Fin n))}
    (h : Frame P F) (hl : L ⊆ F) : Frame P L :=
  ⟨h.1, h.2.1, fun B hb => h.2.2.1 B (hl hb), fun B hb => h.2.2.2 B (hl hb)⟩

private lemma extend_frame {P F L : Finset (Finset (Fin n))} {A : Finset (Fin n)}
    (h : Frame P F) (ha : A ∈ F) (hl : L ⊆ F)
    (hs : ∀ B ∈ L, (A ∩ B).card = 1)
    (hp : ∀ B ∈ L, ∀ X ∈ P, X ∩ A ∩ B = ∅) : Frame (insert A P) L := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hx0 Y hy0 hne
    rcases mem_insert.mp hx0 with rfl | hx
    · rw [inter_comm]
      exact h.2.2.1 _ ha _ ((mem_insert.mp hy0).resolve_left (Ne.symm hne))
    rcases mem_insert.mp hy0 with rfl | hy
    · exact h.2.2.1 _ ha _ hx
    exact h.1 X hx Y hy hne
  · intro X hx0 Y hy0 Z hz0 hxy hxz hyz
    rcases mem_insert.mp hx0 with rfl | hx
    · rw [inter_assoc, inter_comm]
      exact h.2.2.2 _ ha _ ((mem_insert.mp hy0).resolve_left hxy.symm)
        _ ((mem_insert.mp hz0).resolve_left hxz.symm) hyz
    rcases mem_insert.mp hy0 with rfl | hy
    · rw [inter_right_comm]
      exact h.2.2.2 _ ha _ hx _ ((mem_insert.mp hz0).resolve_left hyz.symm) hxz
    rcases mem_insert.mp hz0 with rfl | hz
    · exact h.2.2.2 _ ha _ hx _ hy hxy
    exact h.2.1 X hx Y hy Z hz hxy hxz hyz
  · intro B hb X hx0
    rcases mem_insert.mp hx0 with rfl | hx
    · exact hs B hb
    exact h.2.2.1 B (hl hb) X hx
  · intro B hb X hx0 Y hy0 hne
    rcases mem_insert.mp hx0 with rfl | hx
    · rw [inter_comm X Y]
      exact hp B hb _ ((mem_insert.mp hy0).resolve_left hne.symm)
    rcases mem_insert.mp hy0 with rfl | hy
    · exact hp B hb X hx
    exact h.2.2.2 B (hl hb) X hx Y hy hne

/-- All previously used points on the new block cost at most one quarter
of a row at scale u. -/
private lemma clean {u r m : ℕ} {F P : Finset (Finset (Fin n))} {A : Finset (Fin n)}
    (hr : Rich r m F) (hbound : 4 * u * P.card ≤ r)
    (h : Frame P F) (ha : A ∈ F)
    (hs : F.card ≤ 2 * u * (F.filter (fun B => (A ∩ B).card = 1)).card) :
    ∃ L ⊆ F, F.card ≤ 4 * u * L.card ∧ Frame (insert A P) L := by
  let U := P.biUnion (fun X => X ∩ A)
  let star := fun x : Fin n => F.filter (fun B => {x} ⊆ B)
  let bad := U.biUnion star
  let E := F.filter (fun B => (A ∩ B).card = 1)
  have hU : U.card ≤ P.card := by
    apply card_biUnion_le.trans
    simpa using (sum_const_nat (s := P) (m := 1) (fun X hx => h.2.2.1 A ha X hx)).le
  have hcost : 4 * u * bad.card ≤ F.card := by
    by_cases h0 : P.card = 0
    · have : U = ∅ := card_eq_zero.mp (by omega)
      simp [bad, this]
    apply le_of_mul_le_mul_left _ (show 0 < P.card by omega)
    calc
      _ = 4 * u * P.card * bad.card := by ring
      _ ≤ r * ∑ x ∈ U, (star x).card := Nat.mul_le_mul hbound card_biUnion_le
      _ ≤ ∑ _x ∈ U, F.card := by
        rw [mul_sum]
        apply sum_le_sum
        intro x _
        have hx := hr.2 {x} (singleton_nonempty x)
        simpa [star] using hx.le
      _ ≤ P.card * F.card := by simpa using Nat.mul_le_mul_right F.card hU
  refine ⟨E \ bad, (sdiff_subset.trans (filter_subset _ _)), ?_, ?_⟩
  · have hle : E.card ≤ (E \ bad).card + bad.card := card_le_card_sdiff_add_card
    have hc := Nat.mul_le_mul_left (4 * u) hle
    rw [mul_add] at hc
    change F.card ≤ 2 * u * E.card at hs
    linarith
  · apply extend_frame h ha (sdiff_subset.trans (filter_subset _ _))
    · exact fun B hb => (mem_filter.mp (mem_sdiff.mp hb).1).2
    intro B hb X hx
    apply eq_empty_iff_forall_notMem.mpr
    intro x hxb
    obtain ⟨hxa, hB⟩ := mem_inter.mp hxb
    exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr
      ⟨x, mem_biUnion.mpr ⟨X, hx, hxa⟩, mem_filter.mpr
        ⟨(mem_filter.mp (mem_sdiff.mp hb).1).1, singleton_subset_iff.mpr hB⟩⟩)

private lemma weaken {m r q : ℕ} {F : Finset (Finset (Fin n))}
    (h : Rich r m F) (hm : 0 < m) (hle : q ≤ r) : Rich q m F :=
  restrict_rich (c := 1) h hm le_rfl (by simpa using hle) Subset.rfl (by simp)

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R2_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨a, r, ha, hr, hard⟩ := h1 k hk
  obtain ⟨t, b, s, ht, hb, hs, transv⟩ := h2 k hk
  let u := a + b
  let c := 4 * u
  let q := c * t + r + s
  have hc : 1 ≤ c := by unfold c u; omega
  have hq : 1 ≤ q := by unfold q; omega
  refine ⟨c ^ (k + t) * q, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  intro n m G hm hunif hsize hspread
  let goal := ∃ S ⊆ G, S.card = k ∧ ∃ K : Finset (Fin n),
    ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K
  have win (D : Finset (Finset (Fin n))) (hd : D ⊆ G)
      (hpair : ∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → X ∩ Y = ∅) (hdk : k ≤ D.card) : goal := by
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hdk
    exact ⟨S, hS.trans hd, hcard, ∅, fun X hx Y hy => hpair X (hS hx) Y (hS hy)⟩
  have aux (j : ℕ) : ∀ D P F : Finset (Finset (Fin n)),
      D ⊆ G → P ⊆ G → F ⊆ G →
      (∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → X ∩ Y = ∅) →
      (∀ X ∈ D, ∀ A ∈ F, X ∩ A = ∅) →
      Frame P F → Rich (c ^ j * q) m F →
      P.card ≤ t → k + t ≤ j + D.card + P.card → goal := by
    induction j with
    | zero =>
      intro D P F hd _ _ hpair _ _ _ hp hbudget
      exact win D hd hpair (by omega)
    | succ j ih =>
      intro D P F hd hp hf hpair hcross frame rich hpt budget
      by_cases hdk : k ≤ D.card
      · exact win D hd hpair hdk
      have hbase : q ≤ c ^ (j + 1) * q := Nat.le_mul_of_pos_left _ (by positivity)
      have down (L : Finset (Finset (Fin n))) (hl : L ⊆ F) (hL : F.card ≤ c * L.card) :
          Rich (c ^ j * q) m L :=
        restrict_rich rich (by omega) hc (by rw [pow_succ]; exact le_of_eq (by ring)) hl hL
      have hun (A : Finset (Fin n)) (hA : A ∈ F) : A.card = m := hunif A (hf hA)
      by_cases dis : ∃ A ∈ F, F.card ≤ 2 * u * (F.filter (fun B => A ∩ B = ∅)).card
      · obtain ⟨A, hA, hmany⟩ := dis
        let L := F.filter (fun B => A ∩ B = ∅)
        have hl : L ⊆ F := filter_subset _ _
        have hnew : A ∉ D := by
          intro h
          have hx := hcross A h A hA
          rw [inter_self] at hx
          have hcard := hun A hA
          rw [hx, card_empty] at hcard
          omega
        have hL : F.card ≤ c * L.card :=
          hmany.trans (Nat.mul_le_mul_right _ (by unfold c; omega))
        refine ih (insert A D) P L (insert_subset (hf hA) hd) hp (hl.trans hf)
          ?_ ?_ (shrink frame hl) (down L hl hL) hpt ?_
        · intro X hx Y hy hne
          rcases mem_insert.mp hx with rfl | hx'
          · rw [inter_comm]
            exact hcross Y ((mem_insert.mp hy).resolve_left hne.symm) X hA
          rcases mem_insert.mp hy with rfl | hy'
          · exact hcross X hx' Y hA
          exact hpair X hx' Y hy' hne
        · intro X hx B hB
          rcases mem_insert.mp hx with rfl | hx'
          · exact (mem_filter.mp hB).2
          exact hcross X hx' B (hl hB)
        · rw [card_insert_of_notMem hnew]
          omega
      have small (A : Finset (Fin n)) (hA : A ∈ F) :
          2 * u * (F.filter (fun B => A ∩ B = ∅)).card < F.card :=
        lt_of_not_ge fun h => dis ⟨A, hA, h⟩
      by_cases full : P.card = t
      · have hfp : F ∪ P ⊆ G := union_subset hf hp
        have w := weaken rich (by omega) (show s ≤ c ^ (j+1) * q by apply le_trans _ hbase; unfold q; omega)
        obtain ⟨S, hS, hsun⟩ := transv n m F P hm (fun B hB => hunif B (hfp hB))
          w.1 w.2 (fun A hA => lt_of_le_of_lt
            (Nat.mul_le_mul_right _ (by unfold u; omega)) (small A hA))
          full frame.1 frame.2.1 frame.2.2.1 frame.2.2.2
        exact ⟨S, hS.trans hfp, hsun⟩
      by_cases sing : ∃ A ∈ F, F.card ≤ 2 * u * (F.filter (fun B => (A ∩ B).card = 1)).card
      · obtain ⟨A, hA, hmany⟩ := sing
        have bound : 4 * u * P.card ≤ c ^ (j+1) * q :=
          (Nat.mul_le_mul_left c hpt).trans ((show c*t ≤ q by unfold q; omega).trans hbase)
        obtain ⟨L, hl, hL, frame'⟩ := clean rich bound frame hA hmany
        have hnew : A ∉ P := by
          intro h
          have hx := frame.2.2.1 A hA A h
          rw [inter_self, hun A hA] at hx
          omega
        refine ih D (insert A P) L hd (insert_subset (hf hA) hp) (hl.trans hf)
          hpair (fun X hx B hB => hcross X hx B (hl hB)) frame' (down L hl hL) ?_ ?_
        all_goals rw [card_insert_of_notMem hnew]; omega
      have w := weaken rich (by omega) (show r ≤ c ^ (j+1) * q by apply le_trans _ hbase; unfold q; omega)
      have few (A : Finset (Fin n)) (hA : A ∈ F) :
          a * (F.filter (fun B => (A ∩ B).card ≤ 1)).card < F.card := by
        let Z := F.filter (fun B => A ∩ B = ∅)
        let O := F.filter (fun B => (A ∩ B).card = 1)
        have hsub : F.filter (fun B => (A ∩ B).card ≤ 1) ⊆ Z ∪ O := by
          intro B hB
          obtain ⟨hb', hle⟩ := mem_filter.mp hB
          by_cases hz : (A ∩ B).card = 0
          · exact mem_union_left _ (mem_filter.mpr ⟨hb', card_eq_zero.mp hz⟩)
          exact mem_union_right _ (mem_filter.mpr ⟨hb', by omega⟩)
        have hzero : 2 * u * Z.card < F.card := small A hA
        have hone : 2 * u * O.card < F.card := lt_of_not_ge fun h => sing ⟨A, hA, h⟩
        refine lt_of_le_of_lt (Nat.mul_le_mul (show a ≤ u by unfold u; omega)
          ((card_le_card hsub).trans (card_union_le Z O))) ?_
        linarith
      obtain ⟨S, hS, hsun⟩ := hard n m F hm hun w.1 w.2 few
      exact ⟨S, hS.trans hf, hsun⟩
  exact aux (k+t) ∅ ∅ G (empty_subset _) (empty_subset _) Subset.rfl
    (by simp) (by simp) (by simp [Frame]) ⟨hsize, hspread⟩ (by simp) (by simp)

end OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R4
