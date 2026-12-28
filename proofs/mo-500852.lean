import OMAStatements.S_mo_500852
import Mathlib

-- Problem: Does ho(Sp_ω) admit any nontrivial wide triangulated subcategories? (comment claim)
-- Source: https://mathoverflow.net/questions/500852
-- Credit: @yhay81

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_500852.main := by
  intro C _ _ T _ hIso hBiprod A B f
  obtain ⟨b, ⟨hb⟩, hInl, _, _, hSnd⟩ := hBiprod A B
  simpa using T.comp_mem _ _ hInl (T.comp_mem _ _ (hIso ⟨b.fst ≫ b.inl + b.fst ≫ f ≫ b.inr + b.snd ≫ b.inr,
    b.fst ≫ b.inl - b.fst ≫ f ≫ b.inr + b.snd ≫ b.inr, BinaryCofan.IsColimit.hom_ext hb.isColimit (by simp) (by simp), BinaryCofan.IsColimit.hom_ext hb.isColimit (by simp) (by simp)⟩) hSnd)
