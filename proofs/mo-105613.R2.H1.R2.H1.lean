import OMAReductions.R_mo_105613_R2_H1_R2

-- Credit: @Falcury
-- The ordinal-sum case of MO 105613 in the reduction by @MonMothma1ABY.
/-!
The first nonempty initial block has at least two vertices because there is no
least element. Its size is the largest of the corresponding sizes in the cards.
A card attaining this maximum recovers the first block. A card below it recovers
the complement, by cutting just after the surviving part of the block.
The two card isomorphisms need not agree on any of their common vertices.
-/

namespace SeriesDeck

variable {V : Type} [Finite V] {A B : V → V → Prop} {U W : Set V} {a : V}

/-- Every pair across the cut is oriented from the initial part to its complement. -/
def Cut (A : V → V → Prop) (U : Set V) : Prop :=
  ∀ x ∈ U, ∀ y ∉ U, A x y ∧ ¬ A y x

structure First (A : V → V → Prop) (U : Set V) : Prop where
  cut : Cut A U
  proper : Uᶜ.Nonempty
  survives : ∀ a, ∃ x ∈ U, x ≠ a
  least : ∀ S : Set V, S.Nonempty → Cut A S → U.ncard ≤ S.ncard

lemma chooseFirst (wf : WellFounded A) (bot : ∀ b, ∃ x, x ≠ b ∧ ¬ A b x)
    (series : ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, A u w) :
    ∃ U, First A U := by
  obtain ⟨S, hS, ⟨w, hw⟩, h⟩ := series
  let L : Set (Set V) := {T | T.Nonempty ∧ Cut A T}
  have hs : S ∈ L := ⟨hS, fun x hx y hy =>
    ⟨h x hx y hy, wf.asymmetric x y (h x hx y hy)⟩⟩
  obtain ⟨U, ⟨⟨u, hu⟩, hc⟩, hm⟩ := Set.exists_min_image L Set.ncard
    (Set.toFinite _) ⟨S, hs⟩
  refine ⟨U, hc, ?_, ?_, fun T ht ct => hm T ⟨ht,ct⟩⟩
  · by_contra he
    have hsub : S ⊆ U := fun x _ => by
      by_contra hx
      exact he ⟨x, hx⟩
    have eq := Set.eq_of_subset_of_ncard_le hsub (hm S hs)
    exact he ⟨w, eq ▸ hw⟩
  · intro a
    by_cases ha : u = a
    · subst a
      obtain ⟨x, hx, hn⟩ := bot u
      exact ⟨x, Classical.byContradiction fun hxu => hn (hc u hu x hxu).1, hx⟩
    exact ⟨u, hu, ha⟩

/-- Extend a card isomorphism by matching the missing vertices as well. -/
def CardIso (A B : V → V → Prop) (a : V) (e : Equiv.Perm V) : Prop :=
  ∀ x, x ≠ a → ∀ y, y ≠ a → (A x y ↔ B (e x) (e y))

variable {e : Equiv.Perm V}

omit [Finite V] in
lemma CardIso.rev (h : CardIso A B a e) : CardIso B A (e a) e.symm := by
  intro x hx y hy
  have n : ∀ z, z ≠ e a → e.symm z ≠ a := fun z hz k => hz (e.symm_apply_eq.mp k)
  simpa only [e.apply_symm_apply] using (h _ (n x hx) _ (n y hy)).symm

/-- Outside deletion leaves the first block intact. If any of it went outside W,
the surviving preimage of W would be a strictly smaller nonempty cut. -/
lemma outside (hU : First A U) (hW : First B W) (ha : a ∉ U)
    (h : CardIso A B a e) : U ⊆ e ⁻¹' W := by
  intro x hx
  change e x ∈ W
  by_contra hn
  let T : Set V := {z | e z ∈ W ∧ z ≠ a}
  have ne : T.Nonempty := by
    obtain ⟨w, hw, hwa⟩ := hW.survives (e a)
    exact ⟨e.symm w, by simpa using hw, fun he => hwa (e.symm_apply_eq.mp he)⟩
  have sub : T ⊆ U := by
    intro z hz
    by_contra hzu
    exact (hW.cut (e z) hz.1 (e x) hn).2
      ((h x (fun k => ha (k ▸ hx)) z hz.2).mp (hU.cut x hx z hzu).1)
  have cut : Cut A T := by
    intro z hz y hy
    by_cases k : y = a
    · subst y
      exact hU.cut z (sub hz) a ha
    obtain ⟨hzy, hyz⟩ := hW.cut (e z) hz.1 (e y) (fun he => hy ⟨he,k⟩)
    exact ⟨(h z hz.2 y k).mpr hzy, fun r => hyz ((h y k z hz.2).mp r)⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (hU.least T ne cut)
  have ht : x ∈ T := eq.symm ▸ hx
  exact hn ht.1

omit [Finite V] in
lemma size (e : Equiv.Perm V) (W : Set V) : (e ⁻¹' W).ncard = W.ncard := by
  rw [← Set.ncard_image_of_injective (e ⁻¹' W) e.injective,
    Set.image_preimage_eq _ e.surjective]

lemma exactOutside (hU : First A U) (hW : First B W)
    (card : U.ncard = W.ncard) (ha : a ∉ U) (h : CardIso A B a e) :
    U = e ⁻¹' W := by
  apply Set.eq_of_subset_of_ncard_le (outside hU hW ha h)
  rw [size, card]

/-- Inside deletion. The two cuts on the card are nested, since a pair in opposite
differences would have to be oriented both ways. They also have equal sizes. -/
lemma exactInside (hU : First A U) (hW : First B W)
    (card : U.ncard = W.ncard) (ha : a ∈ U) (hb : e a ∈ W) (h : CardIso A B a e) :
    U = e ⁻¹' W := by
  by_cases hs : U ⊆ e ⁻¹' W
  · exact Set.eq_of_subset_of_ncard_le hs (by rw [size, card])
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hs
  have sub : e ⁻¹' W ⊆ U := by
    intro y hy
    by_contra hny
    have hxa : x ≠ a := fun k => hn (show e x ∈ W by rw [k]; exact hb)
    have hya : y ≠ a := fun k => hny (k.symm ▸ ha)
    exact (hW.cut (e y) hy (e x) hn).2 ((h x hxa y hya).mp (hU.cut x hx y hny).1)
  exact (Set.eq_of_subset_of_ncard_le sub (by rw [size, card])).symm

/-- Use one permutation on the lower block and a different one on the upper block. -/
lemma splice (cu : Cut A U) (cw : Cut B W) (p q : Equiv.Perm V)
    (hp : U = p ⁻¹' W) (hq : U = q ⁻¹' W)
    (lo : ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (p x) (p y))
    (hi : ∀ x ∉ U, ∀ y ∉ U, A x y ↔ B (q x) (q y)) :
    ∃ f : Equiv.Perm V, ∀ x y, A x y ↔ B (f x) (f y) := by
  classical
  let f : V → V := fun x => if x ∈ U then p x else q x
  have mem (x : V) : f x ∈ W ↔ x ∈ U := by
    by_cases h : x ∈ U
    · rw [show f x = p x from if_pos h, hp]; rfl
    · rw [show f x = q x from if_neg h, hq]; rfl
  have inj : Function.Injective f := by
    intro x y he
    have hm : x ∈ U ↔ y ∈ U := by rw [← mem, ← mem y, he]
    by_cases h : x ∈ U
    · exact p.injective (by simpa only [f, if_pos h, if_pos (hm.mp h)] using he)
    · exact q.injective (by simpa only [f, if_neg h, if_neg (mt hm.mpr h)] using he)
  refine ⟨Equiv.ofBijective f inj.bijective_of_finite, ?_⟩
  intro x y
  change A x y ↔ B (f x) (f y)
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · simpa only [f, if_pos hx, if_pos hy] using lo x hx y hy
    · exact iff_of_true (cu x hx y hy).1
        (cw _ ((mem x).mpr hx) _ (mt (mem y).mp hy)).1
  · by_cases hy : y ∈ U
    · exact iff_of_false (cu y hy x hx).2
        (cw _ ((mem y).mpr hy) _ (mt (mem x).mp hx)).2
    · simpa only [f, if_neg hx, if_neg hy] using hi x hx y hy

lemma reconstruct (hU : First A U) (hW : First B W)
    (d : Equiv.Perm V) (cards : ∀ a, ∃ e, CardIso A B a e ∧ e a = d a) :
    ∃ f : Equiv.Perm V, ∀ x y, A x y ↔ B (f x) (f y) := by
  obtain ⟨a, ha⟩ := hU.proper
  obtain ⟨p, cp, _⟩ := cards a
  obtain ⟨w, hw⟩ := hW.proper
  obtain ⟨b, hb⟩ := d.surjective w
  obtain ⟨r, cr, hr⟩ := cards b
  have card : U.ncard = W.ncard := by
    apply le_antisymm
    · exact (Set.ncard_le_ncard (outside hU hW ha cp)).trans_eq (size p W)
    · have h : r b ∉ W := by rw [hr, hb]; exact hw
      exact (Set.ncard_le_ncard (outside hW hU h cr.rev)).trans_eq (size r.symm U)
  obtain ⟨z, hz, _⟩ := hW.survives w
  obtain ⟨c, hc⟩ := d.surjective z
  obtain ⟨q, cq, hq⟩ := cards c
  have hqc : q c ∈ W := by rw [hq, hc]; exact hz
  have hcu : c ∈ U := by
    by_contra hn
    exact hn ((exactOutside hU hW card hn cq).symm ▸ (show c ∈ q ⁻¹' W from hqc))
  exact splice hU.cut hW.cut p q (exactOutside hU hW card ha cp)
    (exactInside hU hW card hcu hqc cq)
    (fun x hx y hy => cp x (fun k => ha (k ▸ hx)) y (fun k => ha (k ▸ hy)))
    (fun x hx y hy => cq x (fun k => hx (k.symm ▸ hcu)) y (fun k => hy (k.symm ▸ hcu)))

end SeriesDeck

open SeriesDeck

theorem OMA.solution : OMA.R_mo_105613_R2_H1_R2.H1 := by
  intro n _ A B wa wb _ _ _ _ _ _ _ _ ba _ bb sa sb deck
  obtain ⟨U, hU⟩ := chooseFirst wa ba sa
  obtain ⟨W, hW⟩ := chooseFirst wb bb sb
  obtain ⟨d, hd⟩ := deck
  apply reconstruct hU hW d
  intro a
  obtain ⟨f, hf⟩ := hd a
  refine ⟨f.extendSubtype, ?_, Classical.byContradiction (f.extendSubtype_not_mem a (not_not.mpr rfl))⟩
  intro x hx y hy
  rw [f.extendSubtype_apply_of_mem x hx, f.extendSubtype_apply_of_mem y hy]
  exact hf ⟨x,hx⟩ ⟨y,hy⟩
