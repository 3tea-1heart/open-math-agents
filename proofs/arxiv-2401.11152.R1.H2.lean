import OMAReductions.R_arxiv_2401_11152_R1

-- Credit: @ckpxgfnksd-max
-- Odd-size branch of #394267. See Spreer and Tobin, arXiv:2401.11152v2, §2.3.
open Finset OMA.S_arxiv_2401_11152

/-- Label the ridge occurrences and count the lower endpoint of each glued pair.
This also covers gluings between two distinct ridges of the same simplex. -/
private theorem even_ridge_count {d n : ℕ} (T : ClosedTriangulation d n) :
    Even (n * (d + 1)) := by
  classical
  let label := Fintype.equivFin (Occurrence d n)
  let first := fun a => label a < label (T.partner a)
  have pairs : (univ.filter first).card = (univ.filter fun a => ¬ first a).card := by
    apply Finset.card_equiv T.partner
    intro a
    simp only [mem_filter, mem_univ, true_and, first, T.partner_involution a, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (label.injective.ne (T.partner_ne a).symm)⟩
  have total := card_filter_add_card_filter_not (s := univ) first
  rw [← pairs, card_univ] at total
  refine ⟨(univ.filter first).card, ?_⟩
  simpa only [Occurrence, Fintype.card_prod, Fintype.card_fin] using total.symm

theorem OMA.solution : OMA.R_arxiv_2401_11152_R1.H2 := by
  intro d n hn _ hd _ T
  exact False.elim ((Nat.not_even_iff_odd.mpr (hn.mul hd.add_one)) (even_ridge_count T))
