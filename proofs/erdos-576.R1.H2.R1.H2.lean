import OMAReductions.R_erdos_576_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Use integer weights for independent sampling at rate 1/r. A discarded
set T has weight (r-1)^|T|. Every surviving forbidden set can be broken
by deleting one more point.
-/

open Finset
open scoped Classical

private theorem total_weight {α : Type} (r : ℕ) (hr : 0 < r) (X : Finset α) :
    ∑ T ∈ X.powerset, (r-1)^T.card = r^X.card := by
  have e := prod_add_one (f := fun _ : α => r - 1) X
  simpa only [prod_const, Nat.sub_add_cancel (show 1 ≤ r from hr)] using e.symm

private theorem keep_weight {α : Type} [DecidableEq α] (r : ℕ) (hr : 0 < r)
    (X A : Finset α) :
    r^A.card * (∑ T ∈ X.powerset, if A ⊆ X \ T then (r-1)^T.card else 0) =
      if A ⊆ X then r^X.card else 0 := by
  by_cases ha : A ⊆ X
  · have hf : X.powerset.filter (fun T => A ⊆ X \ T) = (X \ A).powerset := by
      ext T
      simp only [mem_filter, mem_powerset, subset_iff, mem_sdiff] at *
      exact ⟨fun ⟨hT, h⟩ z hz => ⟨hT hz, fun h' => (h h').2 hz⟩,
        fun h => ⟨fun _ hz => (h hz).1, fun _ hz => ⟨ha hz, fun h' => (h h').2 hz⟩⟩⟩
    rw [← sum_filter, hf, total_weight r hr, ← pow_add, card_sdiff_of_subset ha,
      Nat.add_sub_of_le (card_le_card ha), if_pos ha]
  · have h (T : Finset α) : ¬ A ⊆ X \ T := fun h => ha (h.trans sdiff_subset)
    simp [h, ha]

private theorem weighted_counts {α : Type} [DecidableEq α] (r : ℕ) (hr : 0 < r)
    {β : Type} (X : Finset α) (B : Finset β) (k : ℕ) (F : β → Finset α)
    (hk : ∀ b ∈ B, (F b).card = k) :
    r^k * (∑ T ∈ X.powerset, (r-1)^T.card * (B.filter fun b => F b ⊆ X \ T).card) =
      ∑ b ∈ B, if F b ⊆ X then r^X.card else 0 := by
  have hw (T : Finset α) : (r-1)^T.card * (B.filter fun b => F b ⊆ X \ T).card =
      ∑ b ∈ B, if F b ⊆ X \ T then (r-1)^T.card else 0 := by
    rw [card_filter, mul_sum]
    simp only [mul_ite, mul_one, mul_zero]
  simp_rw [hw]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [← hk b hb]
  exact keep_weight r hr X (F b)

theorem OMA.solution : OMA.R_erdos_576_R1_H2_R1.H2 := by
  intro α X B r hr h6 hB
  let bad (S : Finset α) := B.filter fun b => b ⊆ S
  let w (T : Finset α) := (r-1)^T.card
  have pts : r * (∑ T ∈ X.powerset, w T * (X \ T).card) = X.card * r^X.card := by
    have hw := weighted_counts r hr X X 1 (fun x => {x}) (by simp)
    have he (T : Finset α) : X.filter (fun x => ({x} : Finset α) ⊆ X \ T) = X \ T := by
      ext x
      simp [mem_sdiff]
    simp_rw [he] at hw
    rw [pow_one] at hw
    refine hw.trans ?_
    calc
      _ = ∑ _x ∈ X, r ^ X.card := sum_congr rfl fun x hx => if_pos (by simpa using hx)
      _ = _ := by simp
  have edges : r^6 * (∑ T ∈ X.powerset, w T * (bad (X \ T)).card) ≤ B.card * r^X.card := by
    apply le_trans (weighted_counts r hr X B 6 id h6).le
    exact (sum_le_sum (g := fun _ => r^X.card) (fun _ _ => by split <;> simp)).trans (by simp)
  have ex : ∃ T ∈ X.powerset, X.card + 2*r*(bad (X \ T)).card ≤ 2*r*(X \ T).card := by
    by_contra! hn
    have hh := sum_le_sum (s := X.powerset) fun T hT =>
      Nat.mul_le_mul_left (w T) (Nat.succ_le_of_lt (hn T hT))
    have hmul (T : Finset α) (c : ℕ) : w T * (2*r*c) = 2*r*(w T*c) := by ring
    simp only [Nat.succ_eq_add_one, mul_add, mul_one, hmul, sum_add_distrib] at hh
    rw [← mul_sum, ← sum_mul, ← mul_sum] at hh
    have wt : ∑ T ∈ X.powerset, w T = r^X.card := total_weight r hr X
    rw [wt, mul_assoc 2 r, pts] at hh
    have hupper : 2*r*(∑ T ∈ X.powerset, w T * (bad (X \ T)).card) ≤ X.card*r^X.card := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < r^5 by positivity)
      nlinarith only [edges, Nat.mul_le_mul_right (r^X.card) hB]
    nlinarith only [hh, hupper, show 0 < r^X.card by positivity]
  obtain ⟨T, _, hT⟩ := ex
  let S := X \ T
  let D := bad S
  have hn (b : D) : (b : Finset α).Nonempty := card_pos.mp (by
    rw [h6 _ (mem_filter.mp b.property).1]
    decide)
  let f (b : D) := Classical.choose (hn b)
  let R := D.attach.image f
  have hc : R.card ≤ D.card := card_image_le.trans card_attach.le
  have hle : S.card ≤ (S \ R).card + R.card := card_le_card_sdiff_add_card
  refine ⟨S \ R, sdiff_subset.trans sdiff_subset, ?_, ?_⟩
  · change X.card + 2*r*D.card ≤ 2*r*S.card at hT
    nlinarith only [hT, Nat.mul_le_mul_left (2*r) (show S.card ≤ (S \ R).card + D.card by omega)]
  · intro b hb hsub
    let t : D := ⟨b, mem_filter.mpr ⟨hb, hsub.trans sdiff_subset⟩⟩
    have hft : f t ∈ b := Classical.choose_spec (hn t)
    exact (mem_sdiff.mp (hsub hft)).2 (mem_image.mpr ⟨t, mem_attach _ _, rfl⟩)
