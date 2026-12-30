import OMAReductions.R_oeis_a006960_R1_H2_R1_H3_R1_H2_R1

-- Proof of oeis-a006960.R1.H2.R1.H3.R1.H2.R1.H1
-- Reversing a list reverses its adjacent pairs and swaps the order of each pair,
-- so summing f over adjacent pairs of w.reverse equals summing fun a b => f b a over w.

theorem OMA.solution : OMA.R_oeis_a006960_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro w f
  have h1 : w.reverse.dropLast = w.tail.reverse := by
    cases w with
    | nil => rfl
    | cons a t => simp [List.reverse_cons]
  have h2 : w.reverse.tail = w.dropLast.reverse := by
    cases w using List.reverseRecOn with
    | nil => rfl
    | append_singleton t a => simp
  have hlen : w.tail.length = w.dropLast.length := by simp
  have hrev : ∀ (l1 l2 : List ℕ), l1.length = l2.length →
      List.zipWith f l1.reverse l2.reverse = (List.zipWith f l1 l2).reverse := by
    intro l1 l2 hl
    induction l1 using List.reverseRecOn generalizing l2 with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons b s => simp at hl
    | append_singleton t a ih =>
      cases l2 using List.reverseRecOn with
      | nil => simp at hl
      | append_singleton s b =>
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
        simp [List.reverse_append, List.zipWith_append hl, ih s hl]
  have hcomm : ∀ (l1 l2 : List ℕ),
      List.zipWith f l1 l2 = List.zipWith (fun a b => f b a) l2 l1 := by
    intro l1 l2
    induction l1 generalizing l2 with
    | nil => cases l2 <;> rfl
    | cons a t ih =>
      cases l2 with
      | nil => rfl
      | cons b s => simp [ih s]
  rw [h1, h2, hrev w.tail w.dropLast hlen, List.sum_reverse, hcomm]
