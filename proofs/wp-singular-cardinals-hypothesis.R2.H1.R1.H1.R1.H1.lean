import OMAReductions.R_wp_singular_cardinals_hypothesis_R2_H1_R1_H1_R1

-- Step wp-singular-cardinals-hypothesis.R2.H1.R1.H1.R1.H1
-- Credit: @qwe75983 with OpenAI Codex

/- Order the subtype by its initial ordinal, then extend the relation
by false outside the subset. This also works for the empty set. -/

open Cardinal

theorem OMA.solution : OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R1_H1_R1.H1 := by
  intro Y F
  obtain ⟨r, hr, htype⟩ := Cardinal.exists_ord_eq F
  let R (a b : Y) := ∃ ha : a ∈ F, ∃ hb : b ∈ F, r ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases trichotomous_of r ⟨x, hx⟩ ⟨y, hy⟩ with h | h | h
    · exact Or.inl ⟨hx, hy, h⟩
    · exact (hxy (congrArg Subtype.val h)).elim
    · exact Or.inr ⟨hy, hx, h⟩
  · rintro S hs ⟨z, hz⟩
    obtain ⟨x, hx, hmin⟩ := hr.wf.has_min {v : F | v.val ∈ S} ⟨⟨z, hs hz⟩, hz⟩
    refine ⟨x.val, hx, ?_⟩
    rintro y hy ⟨hyF, _, h⟩
    exact hmin ⟨y, hyF⟩ hy h
  · intro x hx
    let f : ↥{y ∈ F | R y x} → {v : F // r v ⟨x, hx⟩} :=
      fun y => ⟨⟨y.val, y.property.1⟩, y.property.2.choose_spec.choose_spec⟩
    have hi : Function.Injective f := fun a b h =>
      Subtype.ext (congrArg (fun v : {v : F // r v ⟨x, hx⟩} => v.val.val) h)
    exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hi)
      (Cardinal.card_typein_lt (r := r) ⟨x, hx⟩ htype)
