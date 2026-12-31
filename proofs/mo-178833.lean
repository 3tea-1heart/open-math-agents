import OMAStatements.S_mo_178833
import Mathlib

/-!
# Proof of mo-178833: Foundations of Shelah's PCF Theory
-/

section

open Cardinal Function OMA.S_mo_178833

theorem OMA.solution : type_of% @OMA.S_mo_178833.main :=
  by
  intro I X _
  have hlt : ∀ D f g, ltMod X D f g ↔ ¬ leMod X D g f := fun D f g => by
    simp only [ltMod, leMod, ← not_le]
    exact D.eventually_not
  have huniv : ∀ D, IsCofinalMod X D .univ := fun D f => ⟨f, trivial, Filter.univ_mem' fun _ => le_rfl⟩
  have huniq : ∀ D, ∃! κ, HasTrueCof X D κ := fun D => by
    obtain ⟨C, e, h⟩ := csInf_mem (s := {c | ∃ C : Set (∀ i, X i), #C = c ∧ IsCofinalMod X D C}) ⟨_, _, rfl, huniv D⟩
    exact ⟨_, ⟨⟨C, e, h⟩, fun C h => csInf_le' ⟨C, rfl, h⟩⟩,
      fun k hk => le_antisymm ((hk.2 C h).trans_eq e) (csInf_le' hk.1)⟩
  -- A lower bound for the coordinate cofinalities is a lower bound for `pcf X`.
  have hge : ∀ μ, (∀ i (S : Set (X i)), #S < μ → ∃ y, ∀ x ∈ S, x < y) → ∀ l ∈ pcf X, μ ≤ l := by
    intro μ hμ l ⟨D, ⟨C, e, hC⟩, _⟩
    by_contra! h
    choose g hg using fun i => hμ i (eval i '' C) (mk_image_le.trans_lt (e ▸ h))
    obtain ⟨f, hf, hgf⟩ := hC g
    exact (hlt D f g).1 (Filter.univ_mem' fun i => hg i _ ⟨f, hf, rfl⟩) hgf
  refine ⟨fun D => ⟨fun f => Filter.univ_mem' fun _ => le_rfl,
    fun f g h a b => Filter.mem_of_superset (Filter.inter_mem a b) fun _ h => h.1.trans h.2,
    fun f g => D.eventually_or.1 (.of_forall fun _ => le_total _ _), hlt D, fun f g => ?_⟩, huniq,
    fun hne hnomax l hl => ⟨hge _ (fun i S hS => ?_) l hl, fun f hJ hf => ?_⟩,
    fun hne i₀ κ ⟨⟨C, e, hC⟩, hmin⟩ => ?_, fun l ⟨D, _, h⟩ => ?_, hge, ?_⟩
  · simp only [eqMod, le_antisymm_iff]
    exact Filter.eventually_and
  · have := hne i
    obtain ⟨b, hb⟩ := (lt_aleph0_iff_set_finite.1 hS).bddAbove
    exact (hnomax i b).imp fun y hy x hx => (hb hx).trans_lt hy
  · obtain ⟨D, ⟨C, e, hC⟩, hmin⟩ := hl
    by_contra! h
    have key : ∀ S : Set (∀ i, X i), #S < l → ∃ b, ∀ f ∈ S, ltMod X D f b := fun S hS => by
      have : ¬ IsCofinalMod X D S := fun c => (hmin S c).not_gt hS
      simpa [IsCofinalMod, ← hlt] using this
    obtain ⟨φ⟩ : #C ≤ #(Σ j, (f j).out) := by simpa [e] using h
    choose b hb using fun j => key (Subtype.val '' (φ ⁻¹' Set.range (Sigma.mk j)))
      ((mk_image_le.trans <| (mk_preimage_of_injective _ _ φ.injective).trans <|
        mk_range_le.trans_eq (mk_out _)).trans_lt (hf j))
    obtain ⟨c, hc⟩ := key (Set.range b) (mk_range_le.trans_lt hJ)
    obtain ⟨g, hg, hcg⟩ := hC c
    exact (hlt D g c).1 (Filter.mem_of_superset (Filter.inter_mem
      (hb _ g ⟨⟨g, hg⟩, ⟨_, rfl⟩, rfl⟩) (hc _ ⟨_, rfl⟩)) fun _ h => h.1.trans h.2) hcg
  · classical
    have base := fun i => Classical.choice (hne i)
    refine ⟨pure i₀, ⟨update base i₀ '' C, (mk_image_eq (update_injective _ _)).trans e, fun f => ?_⟩,
      fun C' h => ?_⟩
    · obtain ⟨c, hc, hfc⟩ := hC (f i₀)
      exact ⟨_, ⟨c, hc, rfl⟩, by simpa [leMod]⟩
    · refine (hmin (eval i₀ '' C') fun y => ?_).trans mk_image_le
      obtain ⟨g, hg, hyg⟩ := h (update base i₀ y)
      exact ⟨_, ⟨g, hg, rfl⟩, by simpa [leMod] using hyg⟩
  · exact (h _ (huniv D)).trans_eq (mk_univ.trans (mk_pi _))
  · choose D hD using fun l : pcf X => l.2
    simp only [← mk_set, ← mk_uLift]
    refine mk_le_of_injective (f := fun l => ⟨{s | s ∈ D l}⟩) fun a b h => Subtype.ext ?_
    exact (huniq (D b)).unique (Ultrafilter.ext (Set.ext_iff.1 (ULift.up.inj h)) ▸ hD a) (hD b)

end
