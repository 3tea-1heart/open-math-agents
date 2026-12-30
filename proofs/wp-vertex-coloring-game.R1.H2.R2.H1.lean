import OMAReductions.R_wp_vertex_coloring_game_R1_H2_R2

/-!
# Proof of wp-vertex-coloring-game.R1.H2.R2.H1

The new position is the old one (with the vertex v holding any old color) relabelled by e,
with v repainted d. Alice copies her old winning move; once Bob has moved again at most one
vertex is blank, and it always has a legal color (an old legal color lifted by e, a color
from the old winning reply, or d). The triangle hypothesis is only used to find a blank vertex.
-/

section
open OMA.S_wp_vertex_coloring_game Function

theorem OMA.solution : OMA.R_wp_vertex_coloring_game_R1_H2_R2.H1 :=
  by
  intro n k G _ _ s _ _ old e v d hsv hd hcard ⟨x, _, _, hxv, _, _, hsx, _⟩
  simp at hd
  have ready : ∀ {turn t}, AliceWinsFrom G k turn t → NoBlockedVertex G t := fun h => by
    cases h with
    | complete _ _ f => exact fun w hw => by simpa [hw] using f w
    | _ => assumption
  have lift : ∀ t : Fin n → Option (Fin k), t v ≠ none → ∀ u c, LegalMove G t u c →
      LegalMove G (update (Option.map e ∘ t) v (some d)) u (e c) := fun t hv u c h => by
    have : u ≠ v := by rintro rfl; exact hv h.1
    refine ⟨by simp [this, h.1], fun w hw => ?_⟩
    simp [update_apply, ite_eq_iff, Ne.symm (hd c), h.2 w hw]
  have rd : ∀ t : Fin n → Option (Fin k), t v ≠ none → NoBlockedVertex G t →
      NoBlockedVertex G (update (Option.map e ∘ t) v (some d)) := fun t hv h a ha => by
    have : a ≠ v := by rintro rfl; simp at ha
    obtain ⟨c, hc⟩ := h a (by simpa [this] using ha)
    exact ⟨_, lift t hv a c hc⟩
  have finish : ∀ t, NoBlockedVertex G t → (∀ a b, t a = none → t b = none → a = b) →
      AliceWinsFrom G (k + 1) .alice t := fun t N U => by
    by_cases H : ∃ a, t a = none
    · obtain ⟨a, ha⟩ := H
      obtain ⟨c, hc⟩ := N a ha
      refine .alice _ N a c hc (.complete _ _ fun b => Option.ne_none_iff_exists'.mp fun hb => ?_)
      grind [update_apply]
    · exact .complete _ _ (by simpa [← Option.ne_none_iff_exists'] using H)
  have fin : ∀ t : Fin n → Option (Fin k), t v ≠ none → AliceWinsFrom G k .bob t →
      (∀ a b u, t a = none → t b = none → t u = none → a ≠ u → b ≠ u → a = b) →
      AliceWinsFrom G (k + 1) .bob (update (Option.map e ∘ t) v (some d)) := fun t hv win U => by
    refine .bob _ (rd t hv (ready win)) fun u col h => ?_
    obtain ⟨huv, hu⟩ : u ≠ v ∧ t u = none := by simpa [update_apply, ite_eq_iff] using h.1
    have N : ∀ a, update (update (Option.map e ∘ t) v (some d)) u (some col) a = none →
        t a = none ∧ a ≠ u := by simp +contextual [update_apply, ite_eq_iff]
    refine finish _ (fun a ha => ?_) fun a b ha hb =>
      U a b u (N a ha).1 (N b hb).1 hu (N a ha).2 (N b hb).2
    have hta := N a ha
    obtain ⟨c, hc⟩ := ready win a hta.1
    rcases ne_or_eq col (e c) with hcol | rfl
    · refine ⟨e c, ha, fun w hw => ?_⟩
      have := (lift t hv a c hc).2 w hw
      grind [update_apply]
    · by_cases hadj : G.Adj a v
      · have hl : LegalMove G t u c := ⟨hu, fun w hw htw => h.2 w hw (by
          have : w ≠ v := by rintro rfl; exact hc.2 _ hadj htw
          simp [this, htw])⟩
        have w3 : AliceWinsFrom G k .alice (update t u (some c)) := by
          cases win with
          | complete _ _ f => simpa [hu] using f u
          | bob _ _ w => exact w u c hl
        have := rd _ (show update t u (some c) v ≠ none by simp [huv.symm, hv]) (ready w3) a
        rw [comp_update, update_comm huv] at this
        exact this ha
      · refine ⟨d, ha, fun w hw => ?_⟩
        have : w ≠ v := by rintro rfl; exact hadj hw
        simp [update_apply, ite_eq_iff, this, hd]
  cases old with
  | complete _ _ f => simpa [hsv] using f v
  | bob _ r win =>
    obtain ⟨cv, hv⟩ := r v hsv
    suffices AliceWinsFrom G (k + 1) .alice
        (update (Option.map e ∘ update s v (some cv)) v (some d)) by
      simpa [comp_update] using this
    cases win v cv hv with
    | complete _ _ f => simpa [hxv, hsx] using f x
    | alice _ r1 u1 c1 hl1 w2 =>
      have hs1 : update s v (some cv) v ≠ none := by simp
      obtain ⟨hne, hu1⟩ : u1 ≠ v ∧ s u1 = none := by
        simpa [update_apply, ite_eq_iff] using hl1.1
      refine .alice _ (rd _ hs1 r1) u1 (e c1) (lift _ hs1 u1 c1 hl1) ?_
      have := fin _ (show update (update s v (some cv)) u1 (some c1) v ≠ none by
        simp [hne.symm]) w2 fun a b u ha hb hu hau hbu => ?_
      · rwa [comp_update, update_comm hne] at this
      by_contra hab
      simp [update_apply, ite_eq_iff] at ha hb hu
      have := (Finset.card_le_card (show {a, b, u, u1, v} ⊆ Finset.univ.filter (s · = none) by
        simp [Finset.insert_subset_iff, *])).trans hcard
      simp [*] at this

end
