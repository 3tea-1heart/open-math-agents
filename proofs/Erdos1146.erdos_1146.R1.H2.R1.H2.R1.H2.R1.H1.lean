import OMAReductions.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy


open Finset
open scoped BigOperators

namespace OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1_H2_R1

variable {n : ℕ} [NeZero n]

private def Cover (S A B : Finset (ZMod n)) : Prop :=
  ∀ x ∈ A, ∀ s ∈ S, x + s ∈ B

omit [NeZero n] in
private theorem cover_sub {S A B : Finset (ZMod n)} (h0 : 0 ∈ S)
    (h : Cover S A B) : A ⊆ B := by
  intro x hx
  simpa using h x hx 0 h0

private noncomputable def shift (A : Finset (ZMod n)) (t : ZMod n) :=
  A.image (fun x => x + t)

omit [NeZero n] in
private theorem shift_zero (A : Finset (ZMod n)) : shift A 0 = A := by simp [shift]

omit [NeZero n] in
private theorem shift_cover {S A B : Finset (ZMod n)} (h : Cover S A B) (t : ZMod n) :
    Cover S (shift A t) (shift B t) := by
  intro x hx s hs
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨y + s, h y hy s hs, by ac_rfl⟩

omit [NeZero n] in
private theorem shift_next {S A B : Finset (ZMod n)} (h : Cover S A B)
    (h1 : 1 ∈ S) (t : ZMod n) : shift A (t + 1) ⊆ shift B t := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨y + 1, h y hy 1 h1, by ac_rfl⟩

omit [NeZero n] in
private theorem shift_gap (A B : Finset (ZMod n)) (t : ZMod n) :
    ((shift B t) \ (shift A t)).card = (B \ A).card := by
  rw [← card_image_of_injective (B \ A) (add_left_injective t)]
  congr 1
  ext z
  simp only [shift, mem_sdiff, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun h => hn ⟨x, h, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, he⟩
    exact hn (add_right_cancel he ▸ hy)

omit [NeZero n] in
private theorem union_cover {S A B Y Z : Finset (ZMod n)} (hA : Cover S A B)
    (hY : Cover S Y Z) : Cover S (Y ∪ A) (Z ∪ B) := by
  intro x hx s hs
  rcases mem_union.mp hx with hy | ha
  · exact mem_union_left _ (hY x hy s hs)
  · exact mem_union_right _ (hA x ha s hs)

omit [NeZero n] in
private theorem union_gap (A B Y Z : Finset (ZMod n)) :
    ((Z ∪ B) \ (Y ∪ A)).card ≤ (Z \ Y).card + (B \ A).card := by
  calc
    _ ≤ ((Z \ Y) ∪ (B \ A)).card := by
      apply card_le_card
      intro x hx
      simp only [mem_sdiff, mem_union, not_or] at hx ⊢
      rcases hx.1 with hz | hb
      · exact Or.inl ⟨hz, hx.2.1⟩
      · exact Or.inr ⟨hb, hx.2.2⟩
    _ ≤ _ := card_union_le _ _

private theorem sum_outside (A Y : Finset (ZMod n)) :
    (∑ t : ZMod n, ((shift A t) \ Y).card) = A.card * (n - Y.card) := by
  classical
  have hcard (t : ZMod n) : ((shift A t) \ Y).card =
      (A.filter fun x => x + t ∉ Y).card := by
    rw [← card_image_of_injective (A.filter fun x => x + t ∉ Y) (add_left_injective t)]
    congr 1
    ext z
    simp only [shift, mem_sdiff, mem_image, mem_filter]
    aesop
  simp only [hcard, card_filter]
  rw [sum_comm]
  have he (x : ZMod n) : (∑ t : ZMod n, if x + t ∈ Y then 0 else 1) = n - Y.card := by
    calc
      _ = ∑ t : ZMod n, if t ∈ Y then 0 else 1 :=
        Equiv.sum_comp (Equiv.addLeft x) (fun t => if t ∈ Y then 0 else 1)
      _ = (Yᶜ : Finset (ZMod n)).card := by
        simpa only [ite_not] using
          (card_filter (fun t : ZMod n => t ∉ Y) univ).symm.trans
            (congrArg Finset.card (show univ.filter (fun t => t ∉ Y) = Yᶜ by ext; simp))
      _ = _ := by rw [card_compl, ZMod.card]
  simp [he]

private theorem abundant (A Y : Finset (ZMod n)) (hY : 2 * Y.card ≤ n) :
    ∃ t : ZMod n, A.card ≤ 2 * ((shift A t) \ Y).card := by
  by_contra! h
  have hsum : (∑ t : ZMod n, 2 * ((shift A t) \ Y).card) <
      ∑ _t : ZMod n, A.card := by
    apply sum_lt_sum_of_nonempty
    · exact univ_nonempty
    · intro t ht
      exact h t
  rw [← mul_sum, sum_outside] at hsum
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hh : n ≤ 2 * (n - Y.card) := by omega
  have hle := Nat.mul_le_mul_right A.card hh
  exact (not_lt_of_ge (by simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hle)) hsum


private theorem cross {S A B Y Z : Finset (ZMod n)} {m : ℕ}
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (hA : Cover S A B) (hY : Cover S Y Z)
    (hbase : A ⊆ Y) (hsmall : Y.card < m) (t : ZMod n) (hlarge : m ≤ (Y ∪ shift A t).card) :
    ∃ U V : Finset (ZMod n), U.card = m ∧ Cover S U V ∧
      (V \ U).card ≤ (Z \ Y).card + 2 * (B \ A).card := by
  let p := fun j : ℕ => m ≤ (Y ∪ shift A (j : ZMod n)).card
  have hp : ∃ j, p j := ⟨t.val, by simpa [p, ZMod.natCast_zmod_val] using hlarge⟩
  let j := Nat.find hp
  have hj : p j := Nat.find_spec hp
  have hab (i : ℕ) : (Y ∪ shift A (i : ZMod n)) ⊆ Y ∪ shift B (i : ZMod n) :=
    union_subset_union Subset.rfl (cover_sub h0 (shift_cover hA _))
  have hover : (Y ∪ shift A (j : ZMod n)).card ≤ m + (B \ A).card := by
    by_cases hz : j = 0
    · have hjm := hj
      change m ≤ (Y ∪ shift A (j : ZMod n)).card at hjm
      rw [hz, Nat.cast_zero, shift_zero, union_eq_left.mpr hbase] at hjm
      omega
    · let i := j - 1
      have hij : i + 1 = j := by dsimp [i]; omega
      have hprev : (Y ∪ shift A (i : ZMod n)).card < m := by
        exact Nat.lt_of_not_ge (Nat.find_min hp (show i < Nat.find hp by change i < j; omega))
      have hsub : Y ∪ shift A (j : ZMod n) ⊆ Y ∪ shift B (i : ZMod n) := by
        rw [← hij, Nat.cast_add, Nat.cast_one]
        exact union_subset_union Subset.rfl (shift_next hA h1 _)
      have hgap := union_gap (shift A (i : ZMod n)) (shift B (i : ZMod n)) Y Y
      simp [shift_gap] at hgap
      rw [card_sdiff_of_subset (hab i)] at hgap
      have hprevsub := card_le_card (hab i)
      have hle := card_le_card hsub
      omega
  obtain ⟨U, hU, hUm⟩ := exists_subset_card_eq hj
  let V := Z ∪ shift B (j : ZMod n)
  have hc := union_cover (shift_cover hA (j : ZMod n)) hY
  have hs := cover_sub h0 hc
  refine ⟨U, V, hUm, fun x hx s hss => hc x (hU hx) s hss, ?_⟩
  have hgap := union_gap (shift A (j : ZMod n)) (shift B (j : ZMod n)) Y Z
  rw [shift_gap, card_sdiff_of_subset hs] at hgap
  rw [card_sdiff_of_subset (hU.trans hs), hUm]
  change V.card - (Y ∪ shift A (j : ZMod n)).card ≤ _ at hgap
  change V.card - m ≤ _
  have hle : (Y ∪ shift A (j : ZMod n)).card ≤ V.card := card_le_card hs
  change m ≤ (Y ∪ shift A (j : ZMod n)).card at hj
  omega


private theorem amplify {S A B : Finset (ZMod n)} {m : ℕ}
    (hm : 2 * m = n) (h0 : 0 ∈ S) (h1 : 1 ∈ S) (hA : Cover S A B)
    (k : ℕ) {Y Z : Finset (ZMod n)} (hbase : A ⊆ Y) (hY : Cover S Y Z)
    (hy : Y.card ≤ m) (hk : m ≤ Y.card + k * ((A.card + 1) / 2)) :
    ∃ U V : Finset (ZMod n), U.card = m ∧ Cover S U V ∧
      (V \ U).card ≤ (Z \ Y).card + (k + 1) * (B \ A).card := by
  induction k generalizing Y Z with
  | zero =>
      refine ⟨Y, Z, by simpa using le_antisymm hy (by simpa using hk), hY, ?_⟩
      omega
  | succ k ih =>
      by_cases heq : Y.card = m
      · exact ⟨Y, Z, heq, hY, Nat.le_add_right _ _⟩
      have hsmall : Y.card < m := by omega
      obtain ⟨t, ht⟩ := abundant A Y (by omega)
      by_cases hcross : m ≤ (Y ∪ shift A t).card
      · obtain ⟨U, V, hU, hc, hg⟩ := cross h0 h1 hA hY hbase hsmall t hcross
        refine ⟨U, V, hU, hc, hg.trans ?_⟩
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      · have hinc : Y.card + (A.card + 1) / 2 ≤ (Y ∪ shift A t).card := by
          rw [union_comm, ← card_sdiff_add_card]
          omega
        have hk' : m ≤ (Y ∪ shift A t).card + k * ((A.card + 1) / 2) := by
          rw [Nat.succ_mul] at hk
          omega
        obtain ⟨U, V, hU, hc, hg⟩ := ih (hbase.trans subset_union_left)
          (union_cover (shift_cover hA t) hY) (by omega) hk'
        have hu := union_gap (shift A t) (shift B t) Y Z
        rw [shift_gap] at hu
        refine ⟨U, V, hU, hc, ?_⟩
        rw [Nat.add_mul (k + 1) 1, one_mul]
        omega

open scoped Pointwise

private theorem dual {S A B : Finset (ZMod n)} (h : Cover S A B) :
    Cover S (-Bᶜ) (-Aᶜ) := by
  intro x hx s hs
  simp only [mem_neg', mem_compl] at hx ⊢
  intro ha
  apply hx
  have hb := h (-(x + s)) ha s hs
  simpa using hb

private theorem dual_gap {S A B : Finset (ZMod n)}
    (h0 : 0 ∈ S) (h : Cover S A B) :
    ((-Aᶜ) \ (-Bᶜ)).card = (B \ A).card := by
  have hab := cover_sub h0 h
  have hdual := cover_sub h0 (dual h)
  rw [card_sdiff_of_subset hab, card_sdiff_of_subset hdual]
  simp only [card_neg, card_compl, ZMod.card]
  have hle := card_le_card hab
  have hb : B.card ≤ n := by simpa [ZMod.card] using B.card_le_univ
  omega

private theorem normalize {S A B : Finset (ZMod n)} {P D m : ℕ}
    (hm : 2 * m = n) (h0 : 0 ∈ S) (h1 : 1 ∈ S) (h : Cover S A B)
    (hP : n ≤ P * A.card) (hD : n ≤ D * (n - A.card))
    (hgap : 2 * D * (B \ A).card < n) :
    ∃ U V : Finset (ZMod n), 2 * U.card = n ∧ Cover S U V ∧
      (V \ U).card ≤ (P + 2 * D + 2) * (B \ A).card := by
  have low (X Y : Finset (ZMod n)) (K : ℕ) (hc : Cover S X Y)
      (hx : X.card ≤ m) (hk : n ≤ K * X.card) :
      ∃ U V : Finset (ZMod n), 2 * U.card = n ∧ Cover S U V ∧
        (V \ U).card ≤ (K + 2) * (Y \ X).card := by
    have hmul := Nat.mul_le_mul_left K (show X.card ≤ 2 * ((X.card + 1) / 2) by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm K 2, Nat.mul_assoc] at hmul
    obtain ⟨U, V, hu, huv, hgv⟩ := amplify hm h0 h1 hc K Subset.rfl hc hx (by omega)
    refine ⟨U, V, by omega, huv, ?_⟩
    rw [show K + 2 = 1 + (K + 1) by omega, Nat.add_mul, one_mul]
    exact hgv
  by_cases hlow : A.card ≤ m
  · obtain ⟨U, V, hu, hc, hg⟩ := low A B P h hlow hP
    exact ⟨U, V, hu, hc, hg.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · have hab := card_le_card (cover_sub h0 h)
    have hb : B.card ≤ n := by simpa [ZMod.card] using B.card_le_univ
    rw [card_sdiff_of_subset (cover_sub h0 h)] at hgap
    have hadd : n - A.card = (n - B.card) + (B.card - A.card) := by omega
    rw [hadd, Nat.mul_add] at hD
    have hk : n ≤ (2 * D) * (n - B.card) := by
      rw [Nat.mul_assoc] at hgap ⊢
      omega
    obtain ⟨U, V, hu, hc, hg⟩ := low (-Bᶜ) (-Aᶜ) (2 * D) (dual h)
      (by simp only [card_neg, card_compl, ZMod.card]; omega)
      (by simpa only [card_neg, card_compl, ZMod.card] using hk)
    rw [dual_gap h0 h] at hg
    exact ⟨U, V, hu, hc, hg.trans (Nat.mul_le_mul_right _ (by omega))⟩

end OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n P D m inst S A B hm h0 h1 h hp hd hg
  exact OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1_H2_R1.normalize hm h0 h1 h hp hd hg
