import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R2_H1_R1
import Mathlib

-- Step opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R2.H1.R1.H1
-- Credit: @qwe75983 with OpenAI Codex
/-!
# Embedding an oriented star

Embed the two classes of leaves separately. Asymmetry of the chosen
host relation keeps the two images disjoint and excludes the center.
-/

theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R2_H1_R1.H1 := by
  classical
  intro k hk V _ D T hT u star R hR z hout hin
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have cover (i : Fin k) : i = u ∨ T.Adj u i ∨ T.Adj i u := by
    by_cases hi : i = u
    · exact Or.inl hi
    obtain ⟨j, hij⟩ := hT.2.connected.preconnected.exists_adj_of_nontrivial i
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hij with ⟨_, h | h⟩
    · have hj := (star i j h).resolve_left hi
      exact Or.inr (Or.inr (hj ▸ h))
    · have hj := (star j i h).resolve_right hi
      exact Or.inr (Or.inl (hj ▸ h))
  obtain ⟨a⟩ : Nonempty ({i // T.Adj u i} ↪ {v // R z v}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_subtype] using hout)
  obtain ⟨b⟩ : Nonempty ({i // T.Adj i u} ↪ {v // R v z}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_subtype] using hin)
  let f (i : Fin k) : V :=
    if h : T.Adj u i then (a ⟨i, h⟩).val
    else if h : T.Adj i u then (b ⟨i, h⟩).val else z
  have noLoop : ¬ T.Adj u u := fun h => hT.1 u u h h
  have ctr : f u = z := by simp [f, noLoop]
  have outEq {i} (h : T.Adj u i) : f i = (a ⟨i, h⟩).val := by simp [f, h]
  have inEq {i} (h : T.Adj i u) : f i = (b ⟨i, h⟩).val := by simp [f, hT.1 i u h, h]
  have outs {i} (h : T.Adj u i) : R z (f i) := by
    rw [outEq h]
    exact (a ⟨i, h⟩).property
  have ins {i} (h : T.Adj i u) : R (f i) z := by
    rw [inEq h]
    exact (b ⟨i, h⟩).property
  have center {i} (h : f i = z) : i = u := by
    have hzz : ¬ R z z := fun e => (hR z z e).2 e
    rcases cover i with r | r | r
    · exact r
    · exact (hzz (h ▸ outs r)).elim
    · exact (hzz (h ▸ ins r)).elim
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    by_cases hi : i = u
    · exact hi.trans (center (h.symm.trans ((congrArg f hi).trans ctr))).symm
    by_cases hj : j = u
    · exact (center (h.trans ((congrArg f hj).trans ctr))).trans hj.symm
    rcases (cover i).resolve_left hi with hi | hi <;>
      rcases (cover j).resolve_left hj with hj | hj
    · rw [outEq hi, outEq hj] at h
      exact congrArg Subtype.val (a.injective (Subtype.ext h))
    · exact ((hR _ _ (ins hj)).2 (h ▸ outs hi)).elim
    · exact ((hR _ _ (ins hi)).2 (h.symm ▸ outs hj)).elim
    · rw [inEq hi, inEq hj] at h
      exact congrArg Subtype.val (b.injective (Subtype.ext h))
  · intro i j h
    rcases star i j h with rfl | rfl
    · rw [ctr]
      exact (hR _ _ (outs h)).1
    · rw [ctr]
      exact (hR _ _ (ins h)).1
