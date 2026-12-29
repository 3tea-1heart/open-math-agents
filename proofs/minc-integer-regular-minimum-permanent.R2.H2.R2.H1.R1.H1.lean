import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1

-- Step minc-integer-regular-minimum-permanent.R2.H2.R2.H1.R1.H1: hypothesis H1 of reduction minc-integer-regular-minimum-permanent.R2.H2.R2.H1.R1
-- Credit: @benfavre
-- Credit: @minimumnz

open Finset

/-- An injection into Y missing all reserved destinations in B leaves
at least |Y ∩ B| spare positions, with no assumption that B ⊆ Y. -/
theorem SupportedMatching.reserve_gap {α β : Type*} [DecidableEq β]
    (e : α ↪ β) (X : Finset α) (Y B : Finset β)
    (h : ∀ a ∈ X, e a ∈ Y ∧ e a ∉ B) :
    X.card + (Y ∩ B).card ≤ Y.card := by
  have hl : X.card ≤ (Y \ B).card :=
    card_le_card_of_injOn e (fun a ha => mem_sdiff.mpr (h a ha)) e.injective.injOn
  exact (Nat.add_le_add_right hl _).trans_eq (card_sdiff_add_card_inter Y B)

theorem OMA.solution : OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1.H1 := by
  intro n D x v h i z t _ _ _ _ hs
  obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
  split_ifs at hp with pins
  · obtain ⟨rfl, rfl, rfl⟩ := pins
    have supp (b : Fin n) (bx : b ≠ x) (bz : b ≠ z) (bv : b ≠ v) :
        0 < D (p b) b :=
      Nat.pos_of_ne_zero (prod_ne_zero_iff.mp hp b (by simp [bx, bz, bv]))
    constructor
    · intro X Y hx hv hz hY cover
      suffices X.card + (Y ∩ {z}).card ≤ Y.card by simpa [inter_singleton_of_mem hY, Nat.succ_le_iff] using this
      refine SupportedMatching.reserve_gap p.symm.toEmbedding X Y {z} ?_
      intro a ha
      have avoid (b) (hb : p b ∉ X) : p.symm a ≠ b :=
        fun e => hb (by rwa [← e, p.apply_symm_apply])
      refine ⟨cover a ha _ ?_, mt mem_singleton.mp (avoid z hz)⟩
      simpa using supp (p.symm a) (avoid x hx) (avoid z hz) (avoid v hv)
    · intro Y X hx hv hz hX cover
      suffices Y.card + (X ∩ {p z}).card ≤ X.card by simpa [inter_singleton_of_mem hX, Nat.succ_le_iff] using this
      refine SupportedMatching.reserve_gap p.toEmbedding Y X {p z} ?_
      intro b hb
      have bz : b ≠ z := fun e => hz (e ▸ hb)
      exact ⟨cover b hb _ (supp b (fun e => hx (e ▸ hb)) bz (fun e => hv (e ▸ hb))),
        fun e => bz (p.injective (mem_singleton.mp e))⟩
  · exact (hp rfl).elim
